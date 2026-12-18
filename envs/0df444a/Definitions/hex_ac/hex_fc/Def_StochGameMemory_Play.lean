-- Prove2me | Definitions.hex_ac.hex_fc.Def_StochGameMemory_Play
-- name    : StochGameMemory_Play
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:11.600972+00:00
-- url     : https://prove2.me/theorems/acfc9848-0214-5c06-a5af-0e3b69f15e64
-- title:
--   Plays with public memories: memory processes, (m_t)-based and (m̄_t)-based strategies, the joint law P_{σ,τ}, r̄_n, γ_n (§2.1-2.2)
-- statement:
--   **Memory processes and strategies** (§2.2, pp. 6-7, PDF 7-8). A **memory process** has memories $m_1,m_2,\dots$ in a countable set (`ℕ` in §§2-4); the law of $m_{t+1}$ given the public history and $(i_t,j_t,z_{t+1})$ is $\sigma_m(t,m_t,i_t,j_t,z_{t+1})$. It is **stationary** if $\sigma_m$ does not depend on $t$. An **$(m_t)$-based strategy** of Player 1 draws $i_t\sim\sigma_\alpha(t,z_t,m_t)$; it has **time-independent action selection** if $\sigma_\alpha$ does not depend on $t$. An **$(\overline m_t)$-based strategy** of Player 2 draws $j_t$ from a mixed action that is any function of the public history $\overline m_t=(z_1,m_1,i_1,j_1,\dots,z_t,m_t)$.
--
--   **Joint law** (pp. 6-7). From $z_1$ and an initial memory $m_1$: at stage $t$ draw $i_t$ and $j_t$ independently, then $z_{t+1}\sim p(z_t,i_t,j_t)$, then $m_{t+1}$ from the memory updating. `playMeasure` is the induced law on infinite sequences $(z_t,m_t,i_t,j_t)_{t\ge1}$, for an updating kernel that may also read $z_t$; `strictPlayMeasure` is the case of a memory process in the paper's sense (no $z_t$).
--
--   $r_t=r(z_t,i_t,j_t)$, $\bar r_n=\frac1n\sum_{t=1}^n r_t$, $\gamma_n=E\,\bar r_n$, and $\max_{t\le n}m_t$ for $\mathbb N$-valued memories.
--
--   **Formalization Note.** The law is the Ionescu–Tulcea trajectory measure (`Kernel.trajMeasure`): coordinate $t-1$ holds stage $t$, stages are numbered from 1. Stage records carry the discrete σ-algebra, so every function of finitely many stages is measurable; $\bar r_n$ is bounded, so $\gamma_n$ is a genuine expectation (checked in `StochGameMemory_sanity`).
-- source:
--   Hansen, Ibsen-Jensen and Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, §2.1-2.2, pp. 6-7 (PDF 7-8)

import Mathlib
import Definitions.hex_78.hex_10.Def_StochGameMemory_Game

open MeasureTheory ProbabilityTheory Finset

namespace StochGameMemory

/-- One stage record `(z_t, m_t, i_t, j_t)`: the state, the memory, and the two actions of stage
`t` (arXiv:2505.02623v1, §2.2, pp. 6-7, PDF 7-8). It carries the discrete σ-algebra. -/
def Stage (Z Mem I J : Type*) : Type _ := Z × Mem × I × J

namespace Stage

variable {Z Mem I J : Type*}

instance : MeasurableSpace (Stage Z Mem I J) := ⊤

instance : DiscreteMeasurableSpace (Stage Z Mem I J) := ⟨fun _ => trivial⟩

instance [Countable Z] [Countable Mem] [Countable I] [Countable J] :
    Countable (Stage Z Mem I J) :=
  inferInstanceAs (Countable (Z × Mem × I × J))

/-- The state `z_t` of a stage record. -/
def z (s : Stage Z Mem I J) : Z := s.1
/-- The memory `m_t` of a stage record. -/
def m (s : Stage Z Mem I J) : Mem := s.2.1
/-- Player 1's action `i_t` of a stage record. -/
def i (s : Stage Z Mem I J) : I := s.2.2.1
/-- Player 2's action `j_t` of a stage record. -/
def j (s : Stage Z Mem I J) : J := s.2.2.2
/-- Build a stage record. -/
def mk (z : Z) (m : Mem) (i : I) (j : J) : Stage Z Mem I J := (z, m, i, j)

end Stage

/-- A play together with its memory sequence: `ω (t − 1) = (z_t, m_t, i_t, j_t)` for every
stage `t ≥ 1` (coordinates are 0-based, stages 1-based). -/
abbrev Play (Z Mem I J : Type*) : Type _ := ℕ → Stage Z Mem I J

/-- A public history `m̄_t = (z_1, m_1, i_1, j_1, …, z_t, m_t)` (§2.2, p. 7, PDF 8): the list of
the `t − 1` completed stage records, in order, and the current state and memory `(z_t, m_t)`. -/
abbrev PubHist (Z Mem I J : Type*) : Type _ := List (Stage Z Mem I J) × Z × Mem

/-- An `(m̄_t)`-based strategy of Player 2 (§2.2, pp. 6-7, PDF 7-8): its mixed action at stage `t`
is any function of the whole public history `m̄_t = (z_1, m_1, i_1, j_1, …, z_t, m_t)`. -/
abbrev P2Strategy (Z Mem I J : Type*) : Type _ := PubHist Z Mem I J → PMF J

/-- A memory process (§2.2, p. 7, PDF 8), possibly with time-dependent updating: the law of
`m_{t+1}` given `(m̄_t, i_t, j_t, z_{t+1})` is `σ_m(t, m_t, i_t, j_t, z_{t+1})`; it does not read
`z_t`. Memories take values in `Mem` (`ℕ` in §§2-4, an `M`-element set in §5). -/
abbrev MemoryProcess (Z I J Mem : Type*) : Type _ := ℕ → Mem → I → J → Z → PMF Mem

/-- A stationary memory process (§2.2, p. 7, PDF 8): the updating `σ_m(m_t, i_t, j_t, z_{t+1})`
does not depend on `t`. -/
abbrev StationaryMemoryProcess (Z I J Mem : Type*) : Type _ := Mem → I → J → Z → PMF Mem

/-- A stationary memory process as a (time-dependent) memory process. -/
def StationaryMemoryProcess.toProcess {Z I J Mem : Type*} (σm : StationaryMemoryProcess Z I J Mem) :
    MemoryProcess Z I J Mem :=
  fun _ => σm

/-- An `(m_t)`-based strategy of Player 1 (§2.2, p. 7, PDF 8): its mixed action at stage `t` is
`σ_α(t, z_t, m_t)`. -/
abbrev MemStrategy (Z I Mem : Type*) : Type _ := ℕ → Z → Mem → PMF I

/-- An `(m_t)`-based strategy of Player 1 with time-independent action selection:
`σ_α(z_t, m_t)`. -/
abbrev StationaryMemStrategy (Z I Mem : Type*) : Type _ := Z → Mem → PMF I

/-- A time-independent action rule as an `(m_t)`-based strategy. -/
def StationaryMemStrategy.toStrategy {Z I Mem : Type*} (σα : StationaryMemStrategy Z I Mem) :
    MemStrategy Z I Mem :=
  fun _ => σα

namespace StochasticGame

variable {Z I J Mem : Type*}

/-- The stage records `0, …, k` of a trajectory prefix, as a list. -/
def histOf {k : ℕ} (x : (n : Iic k) → Stage Z Mem I J) : List (Stage Z Mem I J) :=
  List.ofFn (fun n : Fin (k + 1) => x ⟨n.val, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp n.isLt)⟩)

/-- Stage 1: `z_1` is the initial state, `m_1` the initial memory, then `i_1 ∼ σ_α(1, z_1, m_1)`
and `j_1 ∼ τ(z_1, m_1)` independently. -/
noncomputable def initPMF (m₁ : Mem) (act : MemStrategy Z I Mem) (τ : P2Strategy Z Mem I J)
    (z₁ : Z) : PMF (Stage Z Mem I J) :=
  (act 1 z₁ m₁).bind fun a => (τ ([], z₁, m₁)).map fun b => Stage.mk z₁ m₁ a b

/-- The transition from stage `t` (record `cur = (z_t, m_t, i_t, j_t)`, completed history `h`
ending with `cur`) to stage `t + 1`: `z_{t+1} ∼ p(z_t, i_t, j_t)`, then
`m_{t+1} ∼ upd(t, z_t, m_t, i_t, j_t, z_{t+1})`, then `i_{t+1} ∼ σ_α(t+1, z_{t+1}, m_{t+1})` and
`j_{t+1} ∼ τ(h, z_{t+1}, m_{t+1})` independently (§2.1-2.2, pp. 6-7, PDF 7-8). -/
noncomputable def stepPMF (Γ : StochasticGame Z I J) (upd : ℕ → Z → Mem → I → J → Z → PMF Mem)
    (act : MemStrategy Z I Mem) (τ : P2Strategy Z Mem I J) (t : ℕ) (h : List (Stage Z Mem I J))
    (cur : Stage Z Mem I J) : PMF (Stage Z Mem I J) :=
  (Γ.p cur.z cur.i cur.j).bind fun z' =>
    (upd t cur.z cur.m cur.i cur.j z').bind fun m' =>
      (act (t + 1) z' m').bind fun a => (τ (h, z', m')).map fun b => Stage.mk z' m' a b

variable [Countable Z] [Countable Mem] [Countable I] [Countable J]

/-- The step kernels of the play-and-memory process: coordinate `k` holds stage `k + 1`. -/
noncomputable def stepKernel (Γ : StochasticGame Z I J)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (k : ℕ) :
    Kernel ((n : Iic k) → Stage Z Mem I J) (Stage Z Mem I J) :=
  Kernel.ofFunOfCountable fun x =>
    (Γ.stepPMF upd act τ (k + 1) (histOf x) (x ⟨k, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure

instance (Γ : StochasticGame Z I J) (upd : ℕ → Z → Mem → I → J → Z → PMF Mem)
    (act : MemStrategy Z I Mem) (τ : P2Strategy Z Mem I J) (k : ℕ) :
    IsMarkovKernel (Γ.stepKernel upd act τ k) :=
  ⟨fun x => by
    simp only [stepKernel, Kernel.ofFunOfCountable, Kernel.coe_mk]
    infer_instance⟩

/-- The joint law of plays and memories on infinite sequences `(z_t, m_t, i_t, j_t)_{t ≥ 1}`,
for an initial memory `m₁`, a memory-updating kernel `upd(t, z_t, m_t, i_t, j_t, z_{t+1})`, an
action rule `σ_α` of Player 1, a strategy `τ` of Player 2 and an initial state `z₁`: the
Ionescu-Tulcea trajectory measure of the step kernels (§2.2, p. 7, PDF 8).

The updating kernel may read `z_t`; a memory process in the paper's strict sense is the special
case `strictPlayMeasure` below. Section 4's process `σ_{ε,M,λ}` reads `z_t` through
`x_t = r(z_t, a_t)` (PDF 11) and is built on this general law. -/
noncomputable def playMeasure (Γ : StochasticGame Z I J) (m₁ : Mem)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (z₁ : Z) : Measure (Play Z Mem I J) :=
  Kernel.trajMeasure (initPMF m₁ act τ z₁).toMeasure (Γ.stepKernel upd act τ)

/-- `P^{z₁}_{σ,τ}` for an `(m_t)`-based strategy `σ = (σ_m, σ_α)` of Player 1 whose memory is a
memory process in the paper's strict sense (`σ_m(t, m_t, i_t, j_t, z_{t+1})`, not reading `z_t`;
§2.2, p. 7, PDF 8), initial memory `m₁`, and a strategy `τ` of Player 2. -/
noncomputable def strictPlayMeasure (Γ : StochasticGame Z I J) (m₁ : Mem)
    (σm : MemoryProcess Z I J Mem) (σα : MemStrategy Z I Mem) (τ : P2Strategy Z Mem I J)
    (z₁ : Z) : Measure (Play Z Mem I J) :=
  Γ.playMeasure m₁ (fun t _ m a b z' => σm t m a b z') σα τ z₁

end StochasticGame

variable {Z I J Mem : Type*}

/-- The memory `m_t` at stage `t ≥ 1` of a play. -/
def memAt (ω : Play Z Mem I J) (t : ℕ) : Mem := (ω (t - 1)).m

/-- The state `z_t` at stage `t ≥ 1` of a play. -/
def stateAt (ω : Play Z Mem I J) (t : ℕ) : Z := (ω (t - 1)).z

/-- The stage payoff `r_t = r(z_t, i_t, j_t)` at stage `t ≥ 1` (§2.1, p. 6, PDF 7). -/
def stagePayoff (Γ : StochasticGame Z I J) (ω : Play Z Mem I J) (t : ℕ) : ℝ :=
  Γ.r (ω (t - 1)).z (ω (t - 1)).i (ω (t - 1)).j

/-- The average payoff of the first `n` stages, `r̄_n = (1/n) Σ_{t=1}^n r_t` (§2.1, p. 6, PDF 7). -/
noncomputable def avgPayoff (Γ : StochasticGame Z I J) (ω : Play Z Mem I J) (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ t ∈ Icc 1 n, stagePayoff Γ ω t

/-- `γ_n = E r̄_n`, the expected average payoff of the first `n` stages under the law `P`
(Theorem 1 (3), p. 8, PDF 9; §5, p. 17, PDF 18). -/
noncomputable def gammaN (Γ : StochasticGame Z I J) (P : Measure (Play Z Mem I J)) (n : ℕ) : ℝ :=
  ∫ ω, avgPayoff Γ ω n ∂P

/-- `max_{t ≤ n} m_t` for `ℕ`-valued memories (`0` for `n = 0`). -/
def maxMem (ω : Play Z ℕ I J) (n : ℕ) : ℕ := (Icc 1 n).sup (memAt ω)

end StochGameMemory


