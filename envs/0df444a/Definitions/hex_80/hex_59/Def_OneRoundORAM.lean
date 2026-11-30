-- Prove2me | Definitions.hex_80.hex_59.Def_OneRoundORAM
-- name    : OneRoundORAM
-- status  : Definition
-- author  : @axhoover
-- created : 2026-11-29T17:24:47.813135+00:00
-- url     : https://prove2.me/theorems/8059fd9c-c326-567a-bf24-8a2f8ad71ff1
-- title:
--   One-round and $k$-round ORAM in the balls-in-bins model
-- statement:
--   This file defines the model used in all statements of the mission.
--
--   **Schemes.** A $k$-round ORAM scheme `Scheme k B₁ B₂ St R N₁ N₂` simulates a virtual array of $N_1$ cells over $B_1$ using a physical array of $N_2$ cells over $B_2$. Physical cells hold `Option B₂`, and every cell starts as $\bot$ (`none`). The scheme has an initial state in `St`. To process an operation (`Op.rd a` or `Op.wr a d`), it performs $k$ rounds of reads. In round $i$ it reads the addresses `access i dr op st ω`, where `dr` is the list of blocks returned by earlier rounds. The function `out` then receives all blocks read and returns three things: the answer (`none` = $\bot$), a list of physical writes, applied in order, and the new state. A one-round scheme is the case $k = 1$.
--
--   **Games.** The randomness $\omega$ is drawn uniformly from the finite nonempty type `R`, once per game. Running a list of operations from the initial configuration produces the server's **transcript**, which lists, for each operation, the physical addresses read and the addresses written.
--   - The **correctness advantage** of a list of operations is the probability that some read returns a value other than the last value written to that virtual address ($\bot$ if there is none).
--   - An **obliviousness adversary** is a list of left/right query pairs (two reads or two writes) together with a predicate on transcripts. Its advantage is $\Pr[\text{guess} \mid \text{right}] - \Pr[\text{guess} \mid \text{left}]$.
--
--   **Resources.**
--   - **Worst-case overhead** $p$: in every situation, at most $p$ reads and at most $p$ writes per operation.
--   - **Amortized overhead** $p$: every list of $Q$ operations, under every $\omega$, produces at most $pQ$ physical reads and writes in total.
--
--   **Balls-in-bins.** Physical blocks are `B₁ ⊕ (Fin w₂ → Bool)`, so a cell holds a **ball** or a $w_2$-bit non-ball string. A state consists of $m$ bits and $r$ registers, each holding a ball or $\bot$. The **state size** is $\log_2$ of the number of states, which equals $m + r\log_2(|B_1|+1)$. A scheme is **balls-in-bins** when three conditions hold:
--   - Its registers start empty.
--   - From every configuration, one step never increases the number of copies of a ball in memory and registers, except that the ball being written may gain one copy. Balls are therefore moved, never duplicated or created.
--   - Any ball it returns was read in that step or sits in a register.
--
--   **Restrictions.**
--   - **$\ell$-partition-restricted:** all rounds except the last read only inside a fixed set of at most $\ell$ physical cells.
--   - **Static:** a read operation leaves physical memory unchanged.

import Mathlib

/-!
# One-round and `k`-round ORAM in the balls-in-bins model

Syntax, games and resource measures for ORAM schemes interacting with an
array-only server, following Cash–Drucker–Hoover, *A Lower Bound for One-Round
Oblivious RAM* (TCC 2020), Definitions 1–6, 8–10.
-/

namespace OneRoundORAM

open Classical

/-- A memory operation on an array of `N` cells holding blocks from `B`:
a read of address `a`, or a write of block `d` to address `a`. -/
inductive Op (N : ℕ) (B : Type) where
  | rd (a : Fin N)
  | wr (a : Fin N) (d : B)

/-- The block written by an operation (`none` for a read). -/
def Op.ball {N : ℕ} {B : Type} : Op N B → Option B
  | .rd _ => none
  | .wr _ d => some d

/-- A `k`-round ORAM scheme (Definitions 1 and 8) simulating a virtual array of
`N₁` cells over `B₁` using a physical array of `N₂` cells over `B₂`, with state
space `St` and randomness space `R`. Physical cells hold `Option B₂`, where
`none` is the initial empty value `⊥`.

* `init` is the initial state.
* `access i dr op st ω` is the list of physical addresses read in round `i`,
  given the blocks `dr` returned by the reads of earlier rounds.
* `out dr op st ω = (dout, w, st')` returns the answer `dout` (`none` = `⊥`),
  the list `w` of physical writes (address, block), applied in order, and the
  new state. -/
structure Scheme (k : ℕ) (B₁ B₂ St R : Type) (N₁ N₂ : ℕ) where
  init : St
  access : Fin k → List (Option B₂) → Op N₁ B₁ → St → R → List (Fin N₂)
  out : List (Option B₂) → Op N₁ B₁ → St → R → Option B₁ × List (Fin N₂ × B₂) × St

/-- A one-round ORAM scheme (Definition 1). -/
abbrev OneRound (B₁ B₂ St R : Type) (N₁ N₂ : ℕ) := Scheme 1 B₁ B₂ St R N₁ N₂

/-- Configuration of the game: client state and physical memory. -/
structure Config (St B₂ : Type) (N₂ : ℕ) where
  st : St
  mem : Fin N₂ → Option B₂

/-- Apply a list of physical writes, in order. -/
def applyWrites {B₂ : Type} {N₂ : ℕ} (M : Fin N₂ → Option B₂) (w : List (Fin N₂ × B₂)) :
    Fin N₂ → Option B₂ :=
  w.foldl (fun M x => Function.update M x.1 (some x.2)) M

variable {k : ℕ} {B₁ B₂ St R : Type} {N₁ N₂ : ℕ}

/-- The accumulated physical reads of all `k` rounds (the `Access` algorithm of
Section 6; for `k = 1` this is just `Access`). -/
def Scheme.reads (O : Scheme k B₁ B₂ St R N₁ N₂) (M : Fin N₂ → Option B₂) (op : Op N₁ B₁)
    (st : St) (ω : R) : List (Fin N₂) :=
  (List.finRange k).foldl (fun rds i => rds ++ O.access i (rds.map M) op st ω) []

/-- One oracle call: returns `(dout, rds, wrts)` and the new configuration. -/
def Scheme.step (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (c : Config St B₂ N₂) (op : Op N₁ B₁) :
    (Option B₁ × List (Fin N₂) × List (Fin N₂)) × Config St B₂ N₂ :=
  let rds := O.reads c.mem op c.st ω
  let o := O.out (rds.map c.mem) op c.st ω
  ((o.1, rds, o.2.1.map Prod.fst), ⟨o.2.2, applyWrites c.mem o.2.1⟩)

/-- Initial configuration: initial state, all physical cells `⊥`. -/
def Scheme.initConfig (O : Scheme k B₁ B₂ St R N₁ N₂) : Config St B₂ N₂ :=
  ⟨O.init, fun _ => none⟩

/-- Run a sequence of operations; returns per-operation `(dout, rds, wrts)`. -/
def Scheme.runFrom (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) :
    Config St B₂ N₂ → List (Op N₁ B₁) → List (Option B₁ × List (Fin N₂) × List (Fin N₂))
  | _, [] => []
  | c, op :: ops => (O.step ω c op).1 :: O.runFrom ω (O.step ω c op).2 ops

/-- Final configuration after running a sequence of operations. -/
def Scheme.configAfter (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) :
    Config St B₂ N₂ → List (Op N₁ B₁) → Config St B₂ N₂
  | c, [] => c
  | c, op :: ops => O.configAfter ω (O.step ω c op).2 ops

/-- The server's view: physical addresses read and written by each operation. -/
def Scheme.transcript (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) (ops : List (Op N₁ B₁)) :
    List (List (Fin N₂) × List (Fin N₂)) :=
  (O.runFrom ω O.initConfig ops).map (·.2)

/-- Correctness failure (game `G^cor`, Figure 1): some read returns a value
different from the last value written to that virtual address (`⊥` if none). -/
def Scheme.failsFrom (O : Scheme k B₁ B₂ St R N₁ N₂) (ω : R) :
    Config St B₂ N₂ → (Fin N₁ → Option B₁) → List (Op N₁ B₁) → Prop
  | _, _, [] => False
  | c, M₁, op :: ops =>
      (match op with
        | .rd a => (O.step ω c op).1.1 ≠ M₁ a
        | .wr _ _ => False) ∨
      O.failsFrom ω (O.step ω c op).2
        (match op with
          | .rd _ => M₁
          | .wr a d => Function.update M₁ a (some d)) ops

/-- Probability of an event under the uniform distribution on a finite type. -/
noncomputable def prob {Ω : Type} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω

/-- Correctness advantage (Definition 2) of the adversary issuing `ops`. -/
noncomputable def Scheme.corAdv [Fintype R] (O : Scheme k B₁ B₂ St R N₁ N₂)
    (ops : List (Op N₁ B₁)) : ℝ :=
  prob (fun ω : R => O.failsFrom ω O.initConfig (fun _ => none) ops)

/-- A left/right query of the obliviousness game: two reads or two writes. -/
inductive QPair (N₁ : ℕ) (B₁ : Type) where
  | rd (a₀ a₁ : Fin N₁)
  | wr (a₀ : Fin N₁) (d₀ : B₁) (a₁ : Fin N₁) (d₁ : B₁)

/-- The operation processed in world `b` (`false` = left, `true` = right). -/
def QPair.pick {N₁ : ℕ} {B₁ : Type} : QPair N₁ B₁ → Bool → Op N₁ B₁
  | .rd a₀ a₁, b => .rd (if b then a₁ else a₀)
  | .wr a₀ d₀ a₁ d₁, b => if b then .wr a₁ d₁ else .wr a₀ d₀

/-- A (non-adaptive) adversary for the obliviousness game (Figure 2): a list of
left/right queries and a guess computed from the server's view. -/
structure OblAdversary (N₁ N₂ : ℕ) (B₁ : Type) where
  queries : List (QPair N₁ B₁)
  guess : List (List (Fin N₂) × List (Fin N₂)) → Prop

/-- `Pr[G^{obl-b}_O(A) = 1]`. -/
noncomputable def Scheme.oblProb [Fintype R] (O : Scheme k B₁ B₂ St R N₁ N₂)
    (A : OblAdversary N₁ N₂ B₁) (b : Bool) : ℝ :=
  prob (fun ω : R => A.guess (O.transcript ω (A.queries.map (·.pick b))))

/-- Obliviousness advantage (Definition 3). -/
noncomputable def Scheme.oblAdv [Fintype R] (O : Scheme k B₁ B₂ St R N₁ N₂)
    (A : OblAdversary N₁ N₂ B₁) : ℝ :=
  O.oblProb A true - O.oblProb A false

/-- Worst-case overhead `p` (Definition 4): every operation reads at most `p`
physical cells and writes at most `p` physical cells. -/
def Scheme.WorstCaseOverhead (O : Scheme k B₁ B₂ St R N₁ N₂) (p : ℕ) : Prop :=
  (∀ M op st ω, (O.reads M op st ω).length ≤ p) ∧
  (∀ dr op st ω, (O.out dr op st ω).2.1.length ≤ p)

/-- Amortized overhead `p` (Definition 4): for every sequence of `Q` operations
and every choice of randomness, at most `p * Q` physical operations in total. -/
def Scheme.AmortizedOverhead (O : Scheme k B₁ B₂ St R N₁ N₂) (p : ℝ) : Prop :=
  ∀ (ops : List (Op N₁ B₁)) (ω : R),
    ((((O.transcript ω ops).map (fun t => t.1.length + t.2.length)).sum : ℕ) : ℝ) ≤ p * ops.length

/-- Balls-in-bins state space: `m` bits and `r` registers holding a ball or `⊥`. -/
abbrev BState (m r : ℕ) (B₁ : Type) := (Fin m → Bool) × (Fin r → Option B₁)

/-- Balls-in-bins physical blocks: balls, or `w₂`-bit non-ball strings. -/
abbrev BBlock (B₁ : Type) (w₂ : ℕ) := B₁ ⊕ (Fin w₂ → Bool)

/-- State size `log₂ |StSp|` (Definition 4). -/
noncomputable def stateSize (m r : ℕ) (B₁ : Type) [Fintype B₁] : ℝ :=
  Real.logb 2 (Fintype.card (BState m r B₁))

/-- Number of copies of ball `b` in physical memory and registers. -/
noncomputable def ballCount {m r w₂ N₂ : ℕ} (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂)
    (b : B₁) : ℕ :=
  (Finset.univ.filter (fun i => c.mem i = some (Sum.inl b))).card +
  (Finset.univ.filter (fun j => c.st.2 j = some b)).card

/-- Balls-in-bins without duplication (Definition 5): registers start empty; in
every step, from every configuration, no ball gains copies except that the
written ball may gain one copy (so balls are moved, not duplicated); and
a returned ball is among the blocks read or in a register. -/
def Scheme.IsBallsInBins {m r w₂ : ℕ}
    (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂) : Prop :=
  O.init.2 = (fun _ => none) ∧
  ∀ (ω : R) (c : Config (BState m r B₁) (BBlock B₁ w₂) N₂) (op : Op N₁ B₁),
    (∀ b : B₁, ballCount (O.step ω c op).2 b ≤
        ballCount c b + (if op.ball = some b then 1 else 0)) ∧
    (∀ b : B₁, (O.step ω c op).1.1 = some b →
        some (Sum.inl b) ∈ (O.reads c.mem op c.st ω).map c.mem ∨ ∃ j, c.st.2 j = some b)

/-- `ℓ`-partition-restricted (Definition 9): all rounds but the last read only
inside a fixed set of at most `ℓ` physical cells. -/
def Scheme.PartitionRestricted (O : Scheme k B₁ B₂ St R N₁ N₂) (ℓ : ℕ) : Prop :=
  ∃ P : Finset (Fin N₂), P.card ≤ ℓ ∧
    ∀ (i : Fin k), i.val + 1 < k → ∀ dr op st ω, ∀ a ∈ O.access i dr op st ω, a ∈ P

/-- Static (Definition 10): a read operation leaves physical memory unchanged. -/
def Scheme.IsStatic (O : Scheme k B₁ B₂ St R N₁ N₂) : Prop :=
  ∀ (M : Fin N₂ → Option B₂) (a : Fin N₁) (st : St) (ω : R),
    applyWrites M (O.out ((O.reads M (.rd a) st ω).map M) (.rd a) st ω).2.1 = M

end OneRoundORAM


