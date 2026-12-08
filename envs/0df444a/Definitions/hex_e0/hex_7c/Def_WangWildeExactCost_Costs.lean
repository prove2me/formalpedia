-- Prove2me | Definitions.hex_e0.hex_7c.Def_WangWildeExactCost_Costs
-- name    : WangWildeExactCost_Costs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:11.574258+00:00
-- url     : https://prove2.me/theorems/e07cd7b7-c14c-5722-9f33-9e725ff34095
-- title:
--   Exact PPT costs of states (20)-(21) and channels (118)-(119), (163)-(164); sequential codes; adaptive strategies; Defs. 4-5; PPT superchannel; $Q_\Theta$
-- statement:
--   Free operations are completely-PPT-preserving channels; costs lie in `EReal` ($+\infty$ if no protocol exists).
--
--   * (Eqs. (20)-(21), p. 5) $E^{(1)}_{\rm PPT}(\rho)=\inf\{\log_2 d: d\ge1,\ \rho=\Lambda(\Phi^d)\}$; $E_{\rm PPT}(\rho)=\limsup_n\frac1nE^{(1)}_{\rm PPT}(\rho^{\otimes n})$ (`stateCost`).
--   * (Eq. (118), p. 12) for a target Choi kernel $J$ on $R\cong A$ and $B$: $\inf\{\log_2 d:d\ge1,\ \Lambda_{\hat A\hat BA\to B}(\Gamma_{RA}\otimes\Phi^d)=J\}$ with $\Lambda$ completely-PPT-preserving (Alice $A\hat A$, Bob $\hat B\to B$), written on matrix units (Eq. (115)): $\langle k|\Lambda(|i\rangle\langle j|_A\otimes\Phi^d)|l\rangle=\langle ik|J|jl\rangle$. `oneShotCost N` uses $J=J^N$; `parCost N` $=\limsup_n\frac1n E^{(1)}_{\rm PPT}(N^{\otimes n})$ with $N^{\otimes n}$ given by its Choi kernel $(J^N)^{\otimes n}$ (Eq. (119)).
--   * (Eq. (155), p. 15) `SeqCode A B n`: resource $\Phi^M_{A_0B_0}$ and completely-PPT-preserving $P^{(s+1)}_{A\,A_s B_s\to A_{s+1}\,B\,B_{s+1}}$, $s<n$, with separable memories. `IsExactSeq N C` is (156)-(160): after inputting $|i_r\rangle\langle j_r|$ and contracting with $\langle k_r|\cdot|l_r\rangle$ in each round, the trace of the final memory operator equals $\prod_{r=1}^n\langle k_r|N(|i_r\rangle\langle j_r|)|l_r\rangle$. $E_{\rm PPT}(N,n)=\inf\log_2M$ over exact codes with $M\ge1$ (Eq. (163)); $E_{\rm PPT}(N)=\limsup_n\frac1nE_{\rm PPT}(N,n)$ (Eq. (164)).
--   * (Eqs. (167)-(171), pp. 16-17) `AdaptiveStrategy A B n`: initial state $\rho_{R_1A_1}$, channels $\mathcal A^{(i)}_{R_iB_i\to R_{i+1}A_{i+1}}$, and $0\le Q_{R_nB_n}\le1$; `realOut` is $\rho_{R_nB_n}$ for the actual channel and `simOut` is $\tau_{R_nB_n}$ for the simulation.
--   * (Eq. (52), p. 8) `superchannel Ppre M Ppost` $=P^{\rm post}_{A_M\hat BB_M\to B}\circ(M_{\hat A\to\hat B}\otimes\mathrm{id})\circ P^{\rm pre}_{A\to\hat AA_MB_M}$.
--   * `IsPPTBinding N`: $N(\rho_{RA})$ is PPT for every state $\rho_{RA}$ with separable $R$ ([HHH00], p. 11).
--   * (Definition 4, p. 20) `IsPPTSimulable N ω`: $\omega$ a state and $N(\rho_A)=P_{AA'B'\to B}(\rho_A\otimes\omega_{A'B'})$ for every state $\rho_A$, $P$ completely-PPT-preserving.
--   * (Definition 5, p. 20) `IsResourceSeizable N ω`: PPT-simulable, and $D_{A_MBB_M\to A'B'}(N(\tau_{A_MAB_M}))=\omega$ for a PPT state $\tau$ and a completely-PPT-preserving $D$.
--   * (Eq. (214), p. 20) $Q_\Theta(N)=\log_2\|T_B\circ N\|_\diamond$, the diamond norm being $\sup\|(\mathrm{id}_R\otimes T_B\circ N)(\rho_{RA})\|_1$ over separable $R$ and states $\rho_{RA}$.
--
--   **Formalization Note** The final memories of a sequential code are traced out rather than taken trivial (equivalent, p. 15). The diamond norm of the Hermiticity-preserving map $T_B\circ N$ is the supremum over input states (attained on pure states).
-- source:
--   X. Wang and M. M. Wilde, Exact entanglement cost of quantum states and channels under PPT-preserving operations, arXiv:1809.09592v2, Eqs. (20)-(21), (52), (118)-(119), (155)-(171), (214), Definitions 4-5, pp. 5-20

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_c8.hex_8e.Def_WangWildeExactCost_Kernels

/-!
# Exact PPT entanglement costs of states and channels; sequential codes; discrimination strategies;
# PPT-simulable, resource-seizable and PPT-binding channels; the PPT superchannel; `Q_Θ`

X. Wang and M. M. Wilde, arXiv:1809.09592v2: Eqs. (20)-(21) (p. 5), Eq. (52) (p. 8),
Proposition 13 / [HHH00] (p. 11), Eqs. (115)-(119) (p. 12), Eqs. (155)-(164) (pp. 15-16),
Eqs. (167)-(171) (pp. 16-17), Definitions 4 and 5 (p. 20), Eq. (214) (p. 20).

Costs take values in `EReal` (`+∞` when no protocol exists). The free operations are the
completely-PPT-preserving channels `IsCPPTChannel` throughout (Ω = PPT).

* `stateOneShotCost ρ = inf {log₂ d : ρ = Λ(Φ^d)}` (Eq. (20)); `stateCost ρ = limsup (1/n)
  stateOneShotCost (ρ^{⊗n})` (Eq. (21)) — the exact PPT cost `E_PPT` of a state.
* `oneShotCostChoi J` — `inf {log₂ d : Λ(Γ_{RA} ⊗ Φ^d) = J}` for a target Choi kernel `J`
  (Eq. (118), exact simulation in the matrix-unit sense (115)); `oneShotCost N` for a channel;
  `parCost N = limsup (1/n) E^{(1)}_PPT(N^{⊗n})` (Eq. (119)).
* `SeqCode A B n` — an `(n, M)` sequential code (Eq. (155)); `IsExactSeq N C` — the exactness
  conditions (156)-(160); `seqCostN N n` (Eq. (163)) and `seqCost N` (Eq. (164)).
* `AdaptiveStrategy A B n` — `{ρ_{R₁A₁}, {A^{(i)}}, Q}` and the two final states `ρ_{R_nB_n}`,
  `τ_{R_nB_n}` of Eqs. (167)-(170).
* `superchannel Ppre M Ppost` (Eq. (52)); `IsPPTBinding N`; `IsPPTSimulable N ω` (Definition 4);
  `IsResourceSeizable N ω` (Definition 5); `QTheta N = log₂ ‖T_B ∘ N‖_⋄` (Eq. (214)).
-/

noncomputable section

open scoped ENNReal ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClassChannel traceSize)

namespace WangWildeExactCost

attribute [local instance] Classical.propDecidable

/-! ### States -/

/-- Eq. (20) (p. 5), Ω = PPT: one-shot exact PPT-entanglement cost of a state,
`E^{(1)}_PPT(ρ) = inf {log₂ d : d ≥ 1, ρ = Λ_{ÂB̂→AB}(Φ^d_{ÂB̂}), Λ completely-PPT-preserving}`. -/
def stateOneShotCost {α β : Type} (ρ : Op (α × β)) : EReal :=
  ⨅ (d : ℕ) (Λ : Op (Fin d × Fin d) → Op (α × β))
    (_ : 1 ≤ d ∧ IsCPPTChannel Λ ∧ Λ (maxEnt d) = ρ), log2E d

/-- Eq. (21) (p. 5): exact PPT-entanglement cost of a state,
`E_PPT(ρ) = limsup_{n→∞} (1/n) E^{(1)}_PPT(ρ^{⊗n})`. -/
def stateCost {α β : Type} (ρ : Op (α × β)) : EReal :=
  Filter.limsup (fun n : ℕ => ((1 / (n : ℝ) : ℝ) : EReal) * stateOneShotCost (bipPow ρ n))
    Filter.atTop

/-! ### Parallel simulation -/

/-- Eq. (118) (p. 12), Ω = PPT, for a target Choi kernel `J` on `R ≅ A` (Alice) and `B` (Bob):
`inf {log₂ d : d ≥ 1, J = Λ_{ÂB̂A→B}(Γ_{RA} ⊗ Φ^d_{ÂB̂})}` over completely-PPT-preserving `Λ`
with Alice's input `A Â`, Bob's input `B̂` and Bob's output `B` (Alice's output trivial). The
equality of Choi operators is written on matrix units, Eqs. (115)-(116):
`⟨k|Λ(|i⟩⟨j|_A ⊗ Φ^d)|l⟩ = ⟨i k|J|j l⟩`. -/
def oneShotCostChoi {A B : Type} (J : Op (A × B)) : EReal :=
  ⨅ (d : ℕ) (Λ : Op ((A × Fin d) × Fin d) → Op (Unit × B))
    (_ : 1 ≤ d ∧ IsCPPTChannel Λ ∧
      ∀ (i j : A) (k l : B), Λ (inputOp i j (maxEnt d)) ((), k) ((), l) = J (i, k) (j, l)),
    log2E d

/-- Eq. (118) (p. 12): one-shot exact PPT simulation cost `E^{(1)}_PPT(N)` of a channel. -/
def oneShotCost {A B : Type} (N : Op A → Op B) : EReal := oneShotCostChoi (choi N)

/-- Eq. (119) (p. 12): exact parallel PPT simulation cost
`E^{(p)}_PPT(N) = limsup_{n→∞} (1/n) E^{(1)}_PPT(N^{⊗n})`, with `N^{⊗n}` given by its Choi
kernel `(J^N)^{⊗n}`. -/
def parCost {A B : Type} (N : Op A → Op B) : EReal :=
  Filter.limsup (fun n : ℕ => ((1 / (n : ℝ) : ℝ) : EReal) * oneShotCostChoi (choiPow N n))
    Filter.atTop

/-! ### Sequential simulation -/

/-- An `(n, M)` **exact sequential channel simulation code** (Eq. (155), p. 15): the resource
`Φ^M_{A₀B₀}` on Alice's memory `memA 0 ≅ Fin M` and Bob's memory `memB 0 ≅ Fin M`, and
completely-PPT-preserving channels `P^{(s+1)}` (`s < n`) from Alice's fresh input `A` and memory
`memA s` and Bob's memory `memB s` to Alice's memory `memA (s+1)` and Bob's channel output `B` and
memory `memB (s+1)`. Memory systems are arbitrary separable spaces (countable index types). -/
structure SeqCode (A B : Type) (n : ℕ) where
  /-- Schmidt rank of the resource state. -/
  M : ℕ
  /-- Alice's memory systems. -/
  memA : ℕ → Type
  /-- Bob's memory systems. -/
  memB : ℕ → Type
  countableA : ∀ s, Countable (memA s)
  countableB : ∀ s, Countable (memB s)
  /-- `A₀ ≅ ℂ^M`. -/
  eA : memA 0 ≃ Fin M
  /-- `B₀ ≅ ℂ^M`. -/
  eB : memB 0 ≃ Fin M
  /-- The channels `P^{(s+1)}_{A_{s+1} A_s B_s → B_{s+1} A_{s+1} B_{s+1}}`. -/
  stage : (s : ℕ) → s < n →
    Op ((A × memA s) × memB s) → Op (memA (s + 1) × (B × memB (s + 1)))
  cppt : ∀ (s : ℕ) (h : s < n), IsCPPTChannel (stage s h)

/-- The resource state `Φ^M_{A₀B₀}` of a sequential code. -/
def SeqCode.resource {A B : Type} {n : ℕ} (C : SeqCode A B n) : Op (C.memA 0 × C.memB 0) :=
  fun p q => maxEnt C.M (C.eA p.1, C.eB p.2) (C.eA q.1, C.eB q.2)

/-- The operators `P^{i₁,j₁,k₁,l₁}_{A₁B₁}, …` of Eqs. (157)-(159): after stage `s`, the memory
operator obtained by inputting `|i_r⟩⟨j_r|` and contracting the output with `⟨k_r|·|l_r⟩`. -/
def SeqCode.contract {A B : Type} {n : ℕ} (C : SeqCode A B n) (i j : ℕ → A) (k l : ℕ → B) :
    (s : ℕ) → Op (C.memA s × C.memB s)
  | 0 => C.resource
  | s + 1 =>
    if h : s < n then
      sliceB (C.stage s h (inputOp (i s) (j s) (C.contract i j k l s))) (k s) (l s)
    else 0

/-- **Exact sequential simulation**, Eqs. (156)-(160) (p. 15): for all basis indices,
`p_{{i_r,j_r,k_r,l_r}} = Π_{r=1}^n ⟨k_r|N(|i_r⟩⟨j_r|)|l_r⟩`. The final memories are traced out
(the paper takes them trivial without loss of generality). -/
def IsExactSeq {A B : Type} {n : ℕ} (N : Op A → Op B) (C : SeqCode A B n) : Prop :=
  ∀ (i j : ℕ → A) (k l : ℕ → B),
    opTrace (C.contract i j k l n) = ∏ r ∈ Finset.range n, N (ketBra (i r) (j r)) (k r) (l r)

/-- Eq. (163) (p. 16): the `n`-shot exact sequential simulation cost
`E_PPT(N, n) = inf {log₂ M : (n, M) exact sequential code}`. -/
def seqCostN {A B : Type} (N : Op A → Op B) (n : ℕ) : EReal :=
  ⨅ (C : SeqCode A B n) (_ : 1 ≤ C.M ∧ IsExactSeq N C), log2E C.M

/-- Eq. (164) (p. 16): the exact (sequential) simulation cost
`E_PPT(N) = limsup_{n→∞} (1/n) E_PPT(N, n)`. -/
def seqCost {A B : Type} (N : Op A → Op B) : EReal :=
  Filter.limsup (fun n : ℕ => ((1 / (n : ℝ) : ℝ) : EReal) * seqCostN N n) Filter.atTop

/-! ### Adaptive discrimination strategies (Sec. IV.C) -/

/-- An adaptive discrimination strategy `{ρ, A, Q}` for `n ≥ 1` channel uses (p. 16): an initial
state `ρ_{R₁A₁}`, channels `A^{(s+1)}_{R_{s+1}B_{s+1} → R_{s+2}A_{s+2}}` (`s + 1 < n`), and a
measurement `{Q_{R_nB_n}, 1 − Q_{R_nB_n}}` (`0 ≤ Q ≤ 1`); `R s` is the reference system before the
`(s+1)`-th use (separable: countable index type). -/
structure AdaptiveStrategy (A B : Type) (n : ℕ) where
  R : ℕ → Type
  countableR : ∀ s, Countable (R s)
  rho : Op (R 0 × A)
  rho_state : IsDensity rho
  adapt : (s : ℕ) → s + 1 < n → Op (R s × B) → Op (R (s + 1) × A)
  adapt_channel : ∀ (s : ℕ) (h : s + 1 < n), IsTraceClassChannel (adapt s h)
  Q : Op (R (n - 1) × B)
  Q_nonneg : IsPSD Q
  Q_le_one : KLE Q (idOp (R (n - 1) × B))

/-- The states `ρ_{R_{s+1}A_{s+1}}` of Eqs. (167)-(168) when the strategy probes the actual
channel `N`. -/
def AdaptiveStrategy.realIn {A B : Type} {n : ℕ} (S : AdaptiveStrategy A B n)
    (N : Op A → Op B) : (s : ℕ) → Op (S.R s × A)
  | 0 => S.rho
  | s + 1 => if h : s + 1 < n then S.adapt s h (ampL N (S.realIn N s)) else 0

/-- The final state `ρ_{R_nB_n} = N(ρ_{R_nA_n})` (Eq. (168), `i = n`). -/
def AdaptiveStrategy.realOut {A B : Type} {n : ℕ} (S : AdaptiveStrategy A B n)
    (N : Op A → Op B) : Op (S.R (n - 1) × B) :=
  ampL N (S.realIn N (n - 1))

/-- The states `τ_{R_{s+1}A_{s+1}A_sB_s}` of Eqs. (169)-(170) when the strategy probes the
simulation `C` (index order `((R, A), A_s), B_s`). -/
def AdaptiveStrategy.simIn {A B : Type} {n : ℕ} (S : AdaptiveStrategy A B n)
    (C : SeqCode A B n) : (s : ℕ) → Op (((S.R s × A) × C.memA s) × C.memB s)
  | 0 => fun p q => S.rho p.1.1 q.1.1 * C.resource (p.1.2, p.2) (q.1.2, q.2)
  | s + 1 =>
    if h : s + 1 < n then
      let σ := ampL (C.stage s (by omega))
        (fun (p q : S.R s × ((A × C.memA s) × C.memB s)) =>
          S.simIn C s (((p.1, p.2.1.1), p.2.1.2), p.2.2) (((q.1, q.2.1.1), q.2.1.2), q.2.2))
      let υ := ampL (S.adapt s h)
        (fun (p q : (C.memA (s + 1) × C.memB (s + 1)) × (S.R s × B)) =>
          σ (p.2.1, (p.1.1, (p.2.2, p.1.2))) (q.2.1, (q.1.1, (q.2.2, q.1.2))))
      fun p q => υ ((p.1.2, p.2), p.1.1) ((q.1.2, q.2), q.1.1)
    else 0

/-- The final state `τ_{R_nB_n}` of the simulation (Eq. (170), `i = n`, final memories traced
out). -/
def AdaptiveStrategy.simOut {A B : Type} {n : ℕ} (S : AdaptiveStrategy A B n)
    (C : SeqCode A B n) : Op (S.R (n - 1) × B) :=
  if h : n - 1 < n then
    let σ := ampL (C.stage (n - 1) h)
      (fun (p q : S.R (n - 1) × ((A × C.memA (n - 1)) × C.memB (n - 1))) =>
        S.simIn C (n - 1) (((p.1, p.2.1.1), p.2.1.2), p.2.2) (((q.1, q.2.1.1), q.2.1.2), q.2.2))
    fun p q => ∑' m : C.memA (n - 1 + 1) × C.memB (n - 1 + 1),
      σ (p.1, (m.1, (p.2, m.2))) (q.1, (m.1, (q.2, m.2)))
  else 0

/-! ### Superchannels and classes of channels -/

/-- Eq. (52) (p. 8): the PPT superchannel
`Θ_PPT(M_{Â→B̂}) = P^post_{A_M B̂ B_M → B} ∘ M_{Â→B̂} ∘ P^pre_{A → Â A_M B_M}`, `M` tensored with
the identity on the memories. `P^pre`: Alice `A` (Bob trivial) → Alice `Â A_M` | Bob `B_M`;
`P^post`: Alice `A_M` | Bob `B̂ B_M` → Bob `B` (Alice trivial). -/
def superchannel {A B Ahat Bhat AM BM : Type} (Ppre : Op (A × Unit) → Op ((Ahat × AM) × BM))
    (M : Op Ahat → Op Bhat) (Ppost : Op (AM × (Bhat × BM)) → Op (Unit × B)) : Op A → Op B :=
  fun X k l =>
    let Y := Ppre (fun p q => X p.1 q.1)
    let Z : Op (AM × (Bhat × BM)) := fun p q =>
      M (fun a a₂ => Y ((a, p.1), p.2.2) ((a₂, q.1), q.2.2)) p.2.1 q.2.1
    Ppost Z ((), k) ((), l)

/-- PPT entanglement binding channel [HHH00] (p. 11): `N_{A→B}(ρ_{RA})` is PPT (cut `R | B`) for
every state `ρ_{RA}` with an arbitrary separable reference `R`. -/
def IsPPTBinding {A B : Type} (N : Op A → Op B) : Prop :=
  ∀ (R : Type) [Countable R] (ρ : Op (R × A)), IsDensity ρ → IsPPT (ampL N ρ)

/-- **Definition 4** (p. 20): `N_{A→B}` is PPT-simulable with resource state `ω_{A'B'}`: `ω` is a
state and some completely-PPT-preserving `P_{AA'B'→B}` (Alice `A A'`, Bob `B'` → Bob `B`)
satisfies `N(ρ_A) = P(ρ_A ⊗ ω_{A'B'})` for every input state `ρ_A`. -/
def IsPPTSimulable {A B A' B' : Type} (N : Op A → Op B) (ω : Op (A' × B')) : Prop :=
  IsDensity ω ∧ ∃ P : Op ((A × A') × B') → Op (Unit × B), IsCPPTChannel P ∧
    ∀ ρ : Op A, IsDensity ρ → ∀ k l : B, P (tensorIn ρ ω) ((), k) ((), l) = N ρ k l

/-- **Definition 5** (p. 20): a PPT-simulable `N_{A→B}` with resource `ω_{A'B'}` is
resource-seizable: there are separable memories `A_M` (Alice), `B_M` (Bob), a PPT state
`τ_{A_MAB_M}` and a completely-PPT-preserving `D_{A_MBB_M→A'B'}` (Alice `A_M` | Bob `B B_M` →
Alice `A'` | Bob `B'`) with `D(N(τ)) = ω`. -/
def IsResourceSeizable {A B A' B' : Type} (N : Op A → Op B) (ω : Op (A' × B')) : Prop :=
  IsPPTSimulable N ω ∧
    ∃ (AM BM : Type) (_ : Countable AM) (_ : Countable BM) (τ : Op ((AM × A) × BM))
      (D : Op (AM × (B × BM)) → Op (A' × B')),
      IsDensity τ ∧ IsPPT τ ∧ IsCPPTChannel D ∧ D (applyMid N τ) = ω

/-- Eq. (214) (p. 20): the partial transposition bound `Q_Θ(N) = log₂ ‖T_B ∘ N‖_⋄`, the diamond
norm being the supremum of `‖(id_R ⊗ T_B ∘ N)(ρ_{RA})‖₁` over separable references `R` and states
`ρ_{RA}`. -/
def QTheta {A B : Type} (N : Op A → Op B) : EReal :=
  log2E (⨆ (R : Type) (_ : Countable R) (ρ : Op (R × A)) (_ : IsDensity ρ),
    traceSize (ptB (ampL N ρ)))

end WangWildeExactCost


