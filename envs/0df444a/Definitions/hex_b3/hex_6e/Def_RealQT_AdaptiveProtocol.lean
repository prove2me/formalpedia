-- Prove2me | Definitions.hex_b3.hex_6e.Def_RealQT_AdaptiveProtocol
-- name    : RealQT_AdaptiveProtocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:09.5408+00:00
-- url     : https://prove2.me/theorems/b36e6047-88f7-5019-a38f-f5cd9f2ca500
-- title:
--   Adaptive multipartite QT protocols and their componentwise RQT counterparts
-- statement:
--   An **adaptive $n$-partite QT protocol** (S.I. C.1) acts on subsystems $S_1,\dots,S_n$ prepared in a state $\rho^{(0)}$. In round $t$, given the previous outcomes $x_{<t}$:
--
--   1. a channel $\mathcal E^{(t,\lambda_t)}_{|x_{<t}}=\bigotimes_{K,\alpha}\mathcal E^{(t,P_\alpha)}_{|x_{<t}}$ is applied, factorising over the blocks $P_\alpha$ of a partition $P(\lambda_t)$; each block channel is completely positive and trace preserving and may change the dimensions of its subsystems (to $1$ to discard, from $1$ to re-prepare);
--   2. a measurement with Kraus operators $N_{x_t}=\bigotimes_{K,\beta}N^{(t,B_\beta)}_{x_{t,\beta}}$ is performed, factorising over the blocks $B_\beta$ of a partition $P(\mu_t)$; the outcome is $x_t=(x_{t,1},\dots,x_{t,q})$, one sub-outcome per block, each block carrying an instrument $\{N^{(t,B_\beta)}_{x}\cdot (N^{(t,B_\beta)}_{x})^\dagger\}_x$.
--
--   Labels, operations and the next dimensions may depend on $x_{<t}$. The probability of an outcome string is
--
--   $$
--   p(x_{\le t})=\operatorname{tr}\big[\mathcal M_{x_t}\circ\mathcal E^{(t)}\circ\cdots\circ\mathcal M_{x_1}\circ\mathcal E^{(1)}(\rho^{(0)})\big],\qquad \mathcal M_{x}(\cdot)=N_x\cdot N_x^\dagger\quad\text{(eqs. (78)–(80))},
--   $$
--
--   and conditional probabilities (76) are ratios of these. The **RQT counterpart** (eqs. (81)–(89)) replaces every block channel by a real channel and every block subchannel by a real subchannel, recombined by $\otimes_K$ over the same blocks, and $\rho^{(0)}$ by a real state, keeping all classical data; subsystem $i$ with complex dimension $d_i$ gets real dimension $2d_i$. This item provides the protocols, their outcome strings, the validity predicate, and the outcome probabilities of a protocol and of the counterpart built from given maps on block channels and block subchannels.
--
--   **Formalization Note** A protocol is a tree: a round stores the next spaces, the channel partition and block channels, the measurement partition, finite sub-outcome sets and block Kraus operators, and a continuation for every outcome; history dependence is the dependence of the continuation on the outcome. Outcome strings $x_{\le t}$, $0\le t\le T$, are paths that may stop before any round. Validity requires nonempty blocks, CPTP block channels and complete block Kraus families $\sum_xN_x^\dagger N_x=\mathbb 1$ (one instrument per block, as in eq. (94)); a globally complete factorised measurement can be rescaled blockwise to this form without changing its subchannels. The counterpart's maps receive only the block (its subsystems and spaces) and the QT block channel, respectively the QT block subchannel $Y\mapsto NYN^\dagger$ as a map.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, S.I. C.1, eqs. (72)–(80), pp. 48–50, and (81)–(89), pp. 50–51, Fig. 5 (p. 48), eq. (94) (p. 53) (PDF pp. 48–53)

import Mathlib
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Matrix ComplexOrder

namespace RealQT

/-!
# Adaptive multipartite QT protocols and their componentwise RQT counterparts (S.I. C.1)

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1, Supplementary Information C.1, eqs. (72)–(80) (pp. 48–50) and
(81)–(89) (pp. 50–51), with Fig. 5 (p. 48) and eq. (94) (p. 53).

An `n`-partite system with subsystems `S₁, …, Sₙ` starts in a state `ρ⁽⁰⁾`. Round `t`, given the
previous outcomes `x_{<t}`, applies
1. a channel `E⁽ᵗ,λₜ⁾_{|x<t} = ⊗_{K,α} E⁽ᵗ,P_α⁾_{|x<t}` (72) factorising over the blocks `P_α` of a
   partition `P(λₜ)` of the subsystems; each block channel is CPTP and may change the dimensions of
   its subsystems (footnote 10: to 1 to discard, from 1 to re-prepare);
2. a measurement with Kraus operators `N_{xₜ} = ⊗_{K,β} N⁽ᵗ,B_β⁾_{x_{t,β}}` (75) factorising over the
   blocks `B_β` of a partition `P(µₜ)`, the outcome being `xₜ = (x_{t,1}, …, x_{t,q})`, one
   sub-outcome per block (Fig. 5; eq. (94): one instrument per block).
The labels `λₜ, µₜ`, the operations and the next spaces may depend on `x_{<t}`. The subchannel of
outcome `xₜ` is `M_{xₜ}(·) = N_{xₜ} · N_{xₜ}†` (78), and the probability of an outcome string is
`p(x_{≤t}) = tr[M_{xₜ} ∘ E⁽ᵗ⁾ ∘ ⋯ ∘ M_{x₁} ∘ E⁽¹⁾ (ρ⁽⁰⁾)]` (79)–(80); conditional probabilities
(76) are ratios of these.

The RQT counterpart (81)–(89) replaces each block channel `E⁽ᵗ,P_α⁾` by a real channel
`RE⁽ᵗ,P_α⁾`, each block subchannel `M⁽ᵗ,B_β⁾_{x_{t,β}}` by a real subchannel `RM⁽ᵗ,B_β⁾_{x_{t,β}}`,
recombined by `⊗_K` over the **same** blocks, and `ρ⁽⁰⁾` by a real state `ρ⁽⁰⁾_ℝ`; the classical data
(labels, outcomes) are unchanged. Subsystem `i` with complex space `κ i` has real space `Fin 2 × κ i`.

**Formalization Note.**
* `Spaces n` records the local spaces of the `n` subsystems at a stage of the protocol.
* `AdaptiveProtocol n S T` is the tree of a `T`-round protocol starting on the spaces `S`: a round
  stores the next spaces `S'`, the channel partition `lam : Fin n → Fin p` and the block channels
  `E α`, the measurement partition `mu : Fin n → Fin q`, the finite sub-outcome sets `X β` and the
  block Kraus operators `N β x`, and the continuation `next x` for every outcome `x = (x_β)_β`.
  History dependence of everything in later rounds is the dependence of `next x` on `x`.
* `Prefix P` is the type of outcome strings `x_{≤t}` for `0 ≤ t ≤ T` (`here` stops the string).
* `IsQT P`: every partition has nonempty blocks (`lam`, `mu` onto), every block channel is CPTP and
  every block's Kraus family is complete, `∑ₓ N†N = 1` (a block instrument). A globally complete
  factorised measurement can always be rescaled blockwise to this form without changing its
  subchannels.
* `qtProb P ρ r = Re tr[T_r(ρ)]` and `rqtProb ΦE ΦM P ρℝ r = tr[RT_r(ρℝ)]`, where `RT_r` uses the
  real block channels `ΦE (E α)` and real block subchannels `ΦM (Y ↦ N Y N†)`, recombined with
  `blockMap` over the same partitions. The maps `ΦE`, `ΦM` see only the block (its set of subsystems
  and spaces) and the QT block operation.
-/

/-- The local spaces of `n` subsystems. -/
structure Spaces (n : ℕ) where
  /-- the index type of the Hilbert space of subsystem `i` -/
  sp : Fin n → Type
  [fin : ∀ i, Fintype (sp i)]
  [dec : ∀ i, DecidableEq (sp i)]

attribute [instance] Spaces.fin Spaces.dec

/-- A `T`-round adaptive `n`-partite QT protocol starting on the subsystem spaces `S`. -/
inductive AdaptiveProtocol (n : ℕ) : Spaces n → ℕ → Type 1
  /-- no further rounds -/
  | stop (S : Spaces n) : AdaptiveProtocol n S 0
  /-- one channel-then-measurement round, followed by an outcome-dependent continuation -/
  | round {S : Spaces n} {T : ℕ} (S' : Spaces n)
      (p : ℕ) (lam : Fin n → Fin p)
      (E : ∀ α : Fin p, Matrix (BlockSpace S.sp lam α) (BlockSpace S.sp lam α) ℂ →
        Matrix (BlockSpace S'.sp lam α) (BlockSpace S'.sp lam α) ℂ)
      (q : ℕ) (mu : Fin n → Fin q)
      (X : Fin q → Type) [xfin : ∀ β, Fintype (X β)]
      (N : ∀ β, X β → Matrix (BlockSpace S'.sp mu β) (BlockSpace S'.sp mu β) ℂ)
      (next : (∀ β, X β) → AdaptiveProtocol n S' T) :
      AdaptiveProtocol n S (T + 1)

/-- A family of maps sending a QT block channel (on the block of subsystems `F`, from spaces `κin`
to spaces `κout`) to a real map on the real block spaces `Fin 2 × κin i → Fin 2 × κout i`. -/
abbrev ChannelMapFamily : Type 1 :=
  (F : Type) → (κin κout : F → Type) →
    (Matrix (∀ i, κin i) (∀ i, κin i) ℂ → Matrix (∀ i, κout i) (∀ i, κout i) ℂ) →
    (Matrix (∀ i, Fin 2 × κin i) (∀ i, Fin 2 × κin i) ℝ →
      Matrix (∀ i, Fin 2 × κout i) (∀ i, Fin 2 × κout i) ℝ)

/-- A family of maps sending a QT block subchannel on the block `F` (spaces `κ`) to a real map. -/
abbrev SubchannelMapFamily : Type 1 :=
  (F : Type) → (κ : F → Type) →
    (Matrix (∀ i, κ i) (∀ i, κ i) ℂ → Matrix (∀ i, κ i) (∀ i, κ i) ℂ) →
    (Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ →
      Matrix (∀ i, Fin 2 × κ i) (∀ i, Fin 2 × κ i) ℝ)

namespace AdaptiveProtocol

variable {n : ℕ}

/-- Outcome strings `x_{≤t}`, `0 ≤ t ≤ T`, of a protocol: `here` ends the string before the next
round, `step x r` records the outcome `x = (x_β)_β` of the current round and continues with a
string `r` of the continuation `next x`. -/
inductive Prefix : {S : Spaces n} → {T : ℕ} → AdaptiveProtocol n S T → Type 1
  | here {S : Spaces n} {T : ℕ} (P : AdaptiveProtocol n S T) : Prefix P
  | step {S : Spaces n} {T : ℕ} {S' : Spaces n} {p : ℕ} {lam : Fin n → Fin p}
      {E : ∀ α : Fin p, Matrix (BlockSpace S.sp lam α) (BlockSpace S.sp lam α) ℂ →
        Matrix (BlockSpace S'.sp lam α) (BlockSpace S'.sp lam α) ℂ}
      {q : ℕ} {mu : Fin n → Fin q} {X : Fin q → Type} [∀ β, Fintype (X β)]
      {N : ∀ β, X β → Matrix (BlockSpace S'.sp mu β) (BlockSpace S'.sp mu β) ℂ}
      {next : (∀ β, X β) → AdaptiveProtocol n S' T}
      (x : ∀ β, X β) (r : Prefix (next x)) : Prefix (round S' p lam E q mu X N next)

/-- The protocol is a valid QT protocol: partitions with nonempty blocks, CPTP block channels and
complete block Kraus families, in every round and after every history. -/
def IsQT : {S : Spaces n} → {T : ℕ} → AdaptiveProtocol n S T → Prop
  | _, _, stop _ => True
  | _, _, @round _ _ _ _ _ lam E _ mu _ _ N next =>
      Function.Surjective lam ∧ Function.Surjective mu ∧ (∀ α, IsCPTP (E α)) ∧
      (∀ β, ∑ x, (N β x)ᴴ * N β x = 1) ∧ ∀ x, IsQT (next x)

/-- QT probability `p(x_{≤t}) = Re tr[M_{xₜ} ∘ E⁽ᵗ⁾ ∘ ⋯ ∘ M_{x₁} ∘ E⁽¹⁾ (ρ)]` of an outcome string
(eqs. (79)–(80)), for an initial (unnormalised) state `ρ`. -/
noncomputable def qtProb : {S : Spaces n} → {T : ℕ} → (P : AdaptiveProtocol n S T) →
    Matrix (∀ i, S.sp i) (∀ i, S.sp i) ℂ → P.Prefix → ℝ
  | _, _, _, ρ, .here _ => (ρ.trace).re
  | _, _, @round _ _ _ _ _ lam E _ mu _ _ N next, ρ, @Prefix.step _ _ _ _ _ _ _ _ _ _ _ _ _ x r =>
      qtProb (next x)
        (blockKron mu (fun β => N β (x β)) * blockMap lam E ρ *
          (blockKron mu (fun β => N β (x β)))ᴴ) r

/-- Probability of an outcome string in the RQT counterpart built componentwise by `ΦE` (block
channels) and `ΦM` (block subchannels) over the same partitions, from a real initial state `ρ`. -/
noncomputable def rqtProb (ΦE : ChannelMapFamily) (ΦM : SubchannelMapFamily) :
    {S : Spaces n} → {T : ℕ} → (P : AdaptiveProtocol n S T) →
    Matrix (∀ i, Fin 2 × S.sp i) (∀ i, Fin 2 × S.sp i) ℝ → P.Prefix → ℝ
  | _, _, _, ρ, .here _ => ρ.trace
  | S, _, @round _ _ _ S' _ lam E _ mu _ _ N next, ρ, @Prefix.step _ _ _ _ _ _ _ _ _ _ _ _ _ x r =>
      rqtProb ΦE ΦM (next x)
        (blockMap (κ' := fun i => Fin 2 × S'.sp i) mu (fun β => ΦM {i // mu i = β} (fun i => S'.sp i.1)
            (fun Y => N β (x β) * Y * (N β (x β))ᴴ))
          (blockMap (κ' := fun i => Fin 2 × S'.sp i) lam (fun α => ΦE {i // lam i = α} (fun i => S.sp i.1) (fun i => S'.sp i.1)
            (E α)) ρ)) r

end AdaptiveProtocol

end RealQT


