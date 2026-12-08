-- Prove2me | Definitions.hex_cd.hex_cc.Def_AmortChanDiv_Discrimination
-- name    : AmortChanDiv_Discrimination
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:46.144603+00:00
-- url     : https://prove2.me/theorems/cdccc10a-92f0-57c2-bc79-47c3ba5fdbca
-- title:
--   Adaptive channel discrimination: $\zeta_n$, $H_n$, $B_n$, $\xi_n$ (29)-(35), energy constraint (40)-(41), and the $n$-copy state quantities
-- statement:
--   Strategies are the published adaptive strategies `AdaptiveStrategy a b n` (Section III.A): an initial state common to both hypotheses on a memory of any finite dimension and the channel input, an arbitrary CPTP map $R_iB_i\to R_{i+1}A_{i+1}$ after each of the first $n-1$ uses, and a final test $0\le Q\le I$ on $R_nB_n$; $\alpha_n$ = `S.errI N`, $\beta_n$ = `S.errII M` (27)-(28), $p,q$ = `probQ S N`, `probQ S M` (25)-(26); `binState p` $=p|0\rangle\langle0|+(1-p)|1\rangle\langle1|$ (107).
--
--   * `rate n x` $=-\frac1n\log_2x$ in `EReal`, $-\log0=+\infty$.
--   * `zetaN ε n N M` $=\sup\{-\frac1n\log\beta_n:\alpha_n\le\varepsilon\}$ (29); `hanN r n N M` $=\inf\{-\frac1n\log(1-\alpha_n):\beta_n\le2^{-rn}\}$ (31); `hoeffN r n N M` $=\sup\{-\frac1n\log\alpha_n:\beta_n\le2^{-rn}\}$ (33); `chernN p n N M` $=\sup-\frac1n\log(p\alpha_n+(1-p)\beta_n)$ (35); all over every adaptive strategy.
--   * `inputState S G i` is the channel input $\rho_{A_{i+1}}$ of the $(i+1)$-th use; `EnergyOK S H E N M` is (40), $\frac1n\sum_i\operatorname{Tr}[H\rho_{A_i}]\le E$, for the inputs under both hypotheses; `zetaNHE` is (41).
--   * `zetaStateN`, `hanStateN`, `hoeffStateN`, `chernStateN`: the same four quantities for two states $\theta^N,\theta^M$ in $n$ copies, optimized over tests $0\le\Lambda\le I$ on $E^{\otimes n}$ with $\alpha_n=\operatorname{Tr}[(I-\Lambda)(\theta^N)^{\otimes n}]$, $\beta_n=\operatorname{Tr}[\Lambda(\theta^M)^{\otimes n}]$.
--
--   **Formalization Note.** The paper's $n\in\mathbb N$ is $n\ge1$; the definitions at $n=0$ are never used. Suprema and infima are in `EReal` ($\sup\emptyset=-\infty$, $\inf\emptyset=+\infty$); the under- and over-barred quantities of (30)-(38) are `liminf`/`limsup` over $n$. The paper never defines the state quantities of Proposition 35 and Theorem 37 explicitly; they are the Section III quantities for $n$ copies of the environment states (Figure 4, (249)). The energy constraint is imposed under both hypotheses, as the proof of Lemma 15 uses (p. 22).
-- source:
--   arXiv:1808.01498v2, Section III, (23)-(44), pp. 7-11; Figure 4 and (249), pp. 40-41

import Mathlib
import Definitions.hex_45.hex_1a.Def_RegChannelRenyi_Discrimination
import Definitions.hex_27.hex_9f.Def_AmortChanDiv_Divergences
import Definitions.hex_df.hex_76.Def_AmortChanDiv_Channels

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap

noncomputable section

open Classical

/-!
# Adaptive channel discrimination: the quantities ζ_n, H_n, B_n, ξ_n (Section III)

Wilde–Berta–Hirche–Kaur, arXiv:1808.01498v2, Section III.A-F, (23)-(44), pp. 7-11, and the
`n`-copy state-discrimination quantities used in Proposition 35 and Theorem 37 (pp. 40-42).

* Strategies are the published `RegChannelRenyi.AdaptiveStrategy a b n` (the paper's `{Q, A}`,
  Section III.A): an initial state `ρ_{R_1A_1} = τ_{R_1A_1}` on a finite memory of any dimension and
  the channel input, an arbitrary CPTP map `R_iB_i → R_{i+1}A_{i+1}` (any finite memory dimension)
  after each of the first `n − 1` uses, the same under both hypotheses, and a final test
  `0 ≤ Q ≤ I` on `R_nB_n`. `S.stateAfter G i` is the state after the `(i+1)`-th use of the unknown
  channel `G`; `S.errI N = α_n = Tr[(I − Q) ρ_{R_nB_n}]` (27) and `S.errII M = β_n = Tr[Q τ_{R_nB_n}]`
  (28), uses indexed `0, …, n − 1`.
* `probQ S G = Tr[Q ρ_{R_nB_n}]` is `p` (25) for `G = N` and `q` (26) for `G = M`.
* `rate n x = −(1/n) log₂ x` in `EReal` with `−log₂ 0 = +∞`. The paper's `n ∈ ℕ` is `n ≥ 1`.
* `zetaN ε n N M` (29), `hanN r n N M` (31), `hoeffN r n N M` (33), `chernN p n N M` (35): suprema
  and infima over all strategies, in `EReal` (`sup ∅ = ⊥`, `inf ∅ = ⊤`). Their `liminf`/`limsup`
  over `n` are the under- and over-barred quantities (30), (32), (34), (37)-(38).
* `inputState S G i = ρ_{A_{i+1}}` is the channel-input state of the `(i+1)`-th use when the unknown
  channel is `G`; `EnergyOK S H E N M` is the average energy constraint (40),
  `(1/n) Σ_i Tr[H ρ_{A_i}] ≤ E`, imposed on the inputs under both hypotheses (`ρ_{A_i}` and
  `τ_{A_i}`). `zetaNHE` etc. are (41)-(44).
* `zetaStateN`, `hanStateN`, `hoeffStateN`, `chernStateN` are the quantities of Section III for
  two states `θ^N, θ^M` on `E` given in `n` copies: optimized over tests `0 ≤ Λ ≤ I` on `E^{⊗n}` with
  `α_n = Tr[(I − Λ)(θ^N)^{⊗n}]`, `β_n = Tr[Λ (θ^M)^{⊗n}]` (Figure 4, (249)).
-/

namespace AmortChanDiv

open RegChannelRenyi

variable {a b e : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype e] [DecidableEq e]

/-- The rate `−(1/n) log₂ x` in `EReal` (`−log₂ 0 = +∞`). -/
def rate (n : ℕ) (x : ℝ) : EReal :=
  (((1 : ℝ) / n : ℝ) : EReal) * -(log2E x)

/-- `Tr[Q_{R_nB_n} ρ_{R_nB_n}]` after the last use of the unknown channel `G`: `p` (25) for
`G = N`, `q` (26) for `G = M`. -/
def probQ {n : ℕ} (S : AdaptiveStrategy a b n) (G : MatrixMap a b ℂ) : ℝ :=
  (S.test * S.stateAfter G (n - 1)).trace.re

/-- The classical binary state `ζ(p) = p|0⟩⟨0| + (1 − p)|1⟩⟨1|` (107). -/
def binState (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(p : ℂ), ((1 - p : ℝ) : ℂ)]

/-- Stein quantity (29): `ζ_n(ε,N,M) = sup_{{Q,A}} {−(1/n) log β_n : α_n ≤ ε}`. -/
def zetaN (ε : ℝ) (n : ℕ) (N M : MatrixMap a b ℂ) : EReal :=
  ⨆ (S : AdaptiveStrategy a b n) (_ : S.errI N ≤ ε), rate n (S.errII M)

/-- Strong converse quantity (31):
`H_n(r,N,M) = inf_{{Q,A}} {−(1/n) log(1 − α_n) : β_n ≤ 2^{−rn}}`. -/
def hanN (r : ℝ) (n : ℕ) (N M : MatrixMap a b ℂ) : EReal :=
  ⨅ (S : AdaptiveStrategy a b n) (_ : S.errII M ≤ (2 : ℝ) ^ (-(r * n))), rate n (1 - S.errI N)

/-- Hoeffding quantity (33): `B_n(r,N,M) = sup_{{Q,A}} {−(1/n) log α_n : β_n ≤ 2^{−rn}}`. -/
def hoeffN (r : ℝ) (n : ℕ) (N M : MatrixMap a b ℂ) : EReal :=
  ⨆ (S : AdaptiveStrategy a b n) (_ : S.errII M ≤ (2 : ℝ) ^ (-(r * n))), rate n (S.errI N)

/-- Chernoff quantity (35): `ξ_n(p,N,M) = sup_{{Q,A}} −(1/n) log(p α_n + (1 − p) β_n)`. -/
def chernN (p : ℝ) (n : ℕ) (N M : MatrixMap a b ℂ) : EReal :=
  ⨆ (S : AdaptiveStrategy a b n), rate n (p * S.errI N + (1 - p) * S.errII M)

/-- The channel-input state `ρ_{A_{i+1}}` of the `(i+1)`-th use (`i = 0, 1, …`) when the unknown
channel is `G`: the `A` marginal of the initial state for `i = 0`, and of
`A^{(i)}(ρ_{R_{i}B_{i}})` afterwards. -/
def inputState {n : ℕ} (S : AdaptiveStrategy a b n) (G : MatrixMap a b ℂ) (i : ℕ) :
    Matrix a a ℂ :=
  match i with
  | 0 => ptraceLeft (Fin (S.dim 0 + 1)) a S.init
  | j + 1 => ptraceLeft (Fin (S.dim (j + 1) + 1)) a (S.maps j (S.stateAfter G j))

/-- The average energy constraint (40) on the channel inputs under both hypotheses:
`(1/n) Σ_{i=1}^n Tr[H ρ_{A_i}] ≤ E` and `(1/n) Σ_{i=1}^n Tr[H τ_{A_i}] ≤ E`. -/
def EnergyOK {n : ℕ} (S : AdaptiveStrategy a b n) (H : Matrix a a ℂ) (E : ℝ)
    (N M : MatrixMap a b ℂ) : Prop :=
  (1 / (n : ℝ)) * ∑ i : Fin n, (H * inputState S N i).trace.re ≤ E ∧
  (1 / (n : ℝ)) * ∑ i : Fin n, (H * inputState S M i).trace.re ≤ E

/-- Energy-constrained Stein quantity `ζ_n(ε,N,M,H,E)` (41). -/
def zetaNHE (ε : ℝ) (n : ℕ) (N M : MatrixMap a b ℂ) (H : Matrix a a ℂ) (E : ℝ) : EReal :=
  ⨆ (S : AdaptiveStrategy a b n) (_ : S.errI N ≤ ε ∧ EnergyOK S H E N M), rate n (S.errII M)

/-- Type-I error `Tr[(I − Λ) (θ^N)^{⊗n}]` of an `n`-copy state test `Λ`. -/
def stateErrI {n : ℕ} (Λ : Matrix (Fin n → e) (Fin n → e) ℂ) (θ : Matrix e e ℂ) : ℝ :=
  ((1 - Λ) * kronPow θ n).trace.re

/-- Type-II error `Tr[Λ (θ^M)^{⊗n}]` of an `n`-copy state test `Λ`. -/
def stateErrII {n : ℕ} (Λ : Matrix (Fin n → e) (Fin n → e) ℂ) (θ : Matrix e e ℂ) : ℝ :=
  (Λ * kronPow θ n).trace.re

/-- `ζ_n(ε, θ^N, θ^M)`: Stein quantity for `n` copies of the states. -/
def zetaStateN (ε : ℝ) (n : ℕ) (θN θM : Matrix e e ℂ) : EReal :=
  ⨆ (Λ : Matrix (Fin n → e) (Fin n → e) ℂ) (_ : IsTest Λ ∧ stateErrI Λ θN ≤ ε),
    rate n (stateErrII Λ θM)

/-- `H_n(r, θ^N, θ^M)`: strong converse quantity for `n` copies of the states. -/
def hanStateN (r : ℝ) (n : ℕ) (θN θM : Matrix e e ℂ) : EReal :=
  ⨅ (Λ : Matrix (Fin n → e) (Fin n → e) ℂ)
    (_ : IsTest Λ ∧ stateErrII Λ θM ≤ (2 : ℝ) ^ (-(r * n))), rate n (1 - stateErrI Λ θN)

/-- `B_n(r, θ^N, θ^M)`: Hoeffding quantity for `n` copies of the states. -/
def hoeffStateN (r : ℝ) (n : ℕ) (θN θM : Matrix e e ℂ) : EReal :=
  ⨆ (Λ : Matrix (Fin n → e) (Fin n → e) ℂ)
    (_ : IsTest Λ ∧ stateErrII Λ θM ≤ (2 : ℝ) ^ (-(r * n))), rate n (stateErrI Λ θN)

/-- `ξ_n(p, θ^N, θ^M)`: Chernoff quantity for `n` copies of the states. -/
def chernStateN (p : ℝ) (n : ℕ) (θN θM : Matrix e e ℂ) : EReal :=
  ⨆ (Λ : Matrix (Fin n → e) (Fin n → e) ℂ) (_ : IsTest Λ),
    rate n (p * stateErrI Λ θN + (1 - p) * stateErrII Λ θM)

end AmortChanDiv


