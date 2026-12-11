-- Prove2me | Definitions.hex_89.hex_cf.Def_AdaptiveRefresh_Main_RAMTapeReplay
-- name    : AdaptiveRefresh_Main_RAMTapeReplay
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T21:11:34.783735+00:00
-- url     : https://prove2.me/theorems/89cf8a3e-92f9-5961-a004-bc6e38b73fcd
-- title:
--   Tape replay for adaptive RAM execution
-- statement:
--   These functions reconstruct the draws and observations of the RAM adversary from the reference tape, including work and the ordering of reported edges.

import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds

open MeasureTheory VehicleRoutingSurvey.Routing
namespace AdaptiveRefresh.Main.RAMImplementation

/-- Immediately before the next draw, the machine has read precisely the
provided prefix. A zero extension is sufficient to find this instruction. -/
def awaitsRAMDraw (P : OnlineProgram) (s : InteractionState) (d : ℕ) : Prop :=
  s.done = false ∧ s.machine.halted = false ∧ s.history.2.2.length = d ∧
  ∃ r, P[s.machine.pc]? = some (.uniform r)

noncomputable def sampledRAMMode (K n m T : ℕ) (η : ℝ) (G : Graph) (S : Strategy)
    (past : List ℝ) : ℕ := by
  classical
  let P := sampledRefreshProgram K
  let s := interaction P n m 0 T η G true S (fun j => past.getD j 0)
  exact if h : ∃ k, awaitsRAMDraw P (s k) past.length then
    let z := s (Nat.find h)
    if z.machine.pc = 717 then z.machine.nr 40 else 0
  else 0

/-- The index of the first accepted Bernoulli draw, or the length if none is accepted. -/
noncomputable def referenceGapIndex (q : ℝ) (ω : ℕ → ℝ) (length : ℕ) : ℕ :=
  if h : ∃ i, i < length ∧ ω i < 1-q then Nat.find h else length

/-- Number of reference tape coordinates consumed by one `referenceGapDraw`. -/
noncomputable def gapStepConsumed (q : ℝ) (length : ℕ) (ω : ℕ → ℝ) : ℕ :=
  min (referenceGapIndex q ω length + 1) length

noncomputable def encodeOnGap (q : ℝ) (length j : ℕ) (x : ℝ) : ℝ :=
  let a := if j < length then q^(j+1) else 0
  let b := q^j
  let lower := if j = 0 then 0 else 1-q
  let upper := if j = 0 then 1-q else 1
  a+(b-a)*((x-lower)/(upper-lower))

/-- Encode the reference outcome and its first draw's residual into the one
uniform value seen by the RAM strategy. -/
noncomputable def referenceGapDraw (q : ℝ) (ω : ℕ → ℝ) (length : ℕ) : ℝ :=
  encodeOnGap q length (referenceGapIndex q ω length) (ω 0)

/-- Joint output of one skip-sampling draw on the reference tape: the simulated
RAM uniform draw and the remaining unconsumed reference tape. -/
noncomputable def gapStepPair (q : ℝ) (length : ℕ) (ω : ℕ → ℝ) : ℝ × (ℕ → ℝ) :=
  (referenceGapDraw q ω length, fun i => ω (gapStepConsumed q length ω + i))

/-- Single adaptive step: `mode = 0` takes one raw draw, `mode = length + 1` takes
one `referenceGapDraw` of block length `length + 1`. -/
noncomputable def adaptiveStep (q : ℝ) (mode : ℕ) (ω : ℕ → ℝ) : ℝ × (ℕ → ℝ) :=
  match mode with
  | 0 => (ω 0, fun i => ω (1 + i))
  | length + 1 => gapStepPair q (length + 1) ω

/-- Prepend a single uniform draw to an infinite tape. -/
def tapeCons (p : ℝ × (ℕ → ℝ)) : ℕ → ℝ
  | 0 => p.1
  | k + 1 => p.2 k

/-- `N`-step causal adaptive tape coupling transforming `ω_ref` to `ω_ram`. -/
noncomputable def adaptiveTapeCoupling {State : Type*} (q : ℝ)
    (mode : State → ℕ) (nextState : State → ℝ → State) :
    ℕ → State → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, _, ω => ω
  | N + 1, st, ω =>
    let step := adaptiveStep q (mode st) ω
    tapeCons (step.1, adaptiveTapeCoupling q mode nextState N (nextState st step.1) step.2)

def awaitsRAMQuery (P : OnlineProgram) (s : InteractionState) (d : ℕ) : Prop :=
  s.done = false ∧ s.machine.halted = false ∧ s.history.2.2.length = d ∧ P[s.machine.pc]? = some .yield

def paddedRefTape (xs : List ℝ) (j : ℕ) : ℝ := xs[j]?.getD 0

/-- Number of reference draws consumed by one RAM draw, including the
single raw draw used by a contraction. -/
noncomputable def adaptiveReadCount (q : ℝ) : ℕ → (ℕ → ℝ) → ℕ
  | 0, _ => 1
  | k+1, ω => gapStepConsumed q (k+1) ω

noncomputable def referenceCursor {σ : Type*} (q : ℝ) (mode : σ → ℕ) (next : σ → ℝ → σ) :
    ℕ → σ → (ℕ → ℝ) → ℕ
  | 0, _, _ => 0
  | k+1, st, ω =>
    let r := adaptiveStep q (mode st) ω
    adaptiveReadCount q (mode st) ω + referenceCursor q mode next k (next st r.1) r.2

theorem adaptiveReadCount_pos (q : ℝ) (k : ℕ) (ω : ℕ → ℝ) :
    0 < adaptiveReadCount q k ω := by
  cases k <;> simp [adaptiveReadCount,gapStepConsumed]

theorem referenceCursor_strict {σ : Type*} (q : ℝ) (mode : σ → ℕ) (next : σ → ℝ → σ)
    (st : σ) (ω : ℕ → ℝ) : StrictMono (fun k => referenceCursor q mode next k st ω) := by
  apply strictMono_nat_of_lt_succ
  intro k
  induction k generalizing st ω with
  | zero => simp [referenceCursor,adaptiveReadCount_pos]
  | succ k ih =>
    simp only [referenceCursor,Nat.add_lt_add_iff_left]
    exact ih _ _

private theorem exists_after_history {σ : Type*} (q : ℝ) (mode : σ → ℕ) (next : σ → ℝ → σ)
    (st : σ) (xs : List ℝ) : ∃ k, xs.length < referenceCursor q mode next k st (paddedRefTape xs) :=
  ⟨xs.length+1,lt_of_lt_of_le (Nat.lt_succ_self _) ((referenceCursor_strict q mode next st _).id_le _)⟩

/-- Recover the number of completed RAM draws from just the number and
values of the exposed reference cells. -/
noncomputable def decodedDrawCount {σ : Type*} (q : ℝ) (mode : σ → ℕ) (next : σ → ℝ → σ)
    (st : σ) (xs : List ℝ) : ℕ := Nat.find (exists_after_history q mode next st xs) - 1

/-- The complete public packet passed to an adaptive strategy at a yield,
including the actual RAM clock and the packed output order. -/
def queryPacket (s : InteractionState) : History :=
  let H := readOutput s.machine
  (s.history.1 ++ [s.work+1,H.length] ++ H.flatMap (fun e => [e.id,e.u,e.v]),
   s.history.2.1 ++ H.map Edge.weight,s.history.2.2)

private def appendDraw (xs : List ℝ) (y : ℝ) := xs ++ [y]

/-- Replay the RAM on the exposed reference draws and deliver its first query at the
decoded draw count. A malformed history with no such query receives an empty update. -/
noncomputable def sampledReplayStrategy (K n m T N : ℕ) (η q : ℝ) (G : Graph) (S : Strategy) :
    Strategy := by
  classical
  intro hist
  let mode := sampledRAMMode K n m T η G S
  let P := sampledRefreshProgram K
  let xs := hist.2.2
  let d := decodedDrawCount q mode appendDraw [] xs
  let ram := adaptiveTapeCoupling q mode appendDraw N [] (paddedRefTape xs)
  let s := interaction P n m 0 T η G true S ram
  exact if h : ∃ k, awaitsRAMQuery P (s k) d then S (queryPacket (s (Nat.find h))) else ([],[])

noncomputable abbrev replayTape (K n m T : ℕ) (η q : ℝ) (G : Graph) (S : Strategy) :=
  adaptiveTapeCoupling q (sampledRAMMode K n m T η G S) (fun xs y => xs++[y])
    (8*(G.length+1)^2+G.length+2) []

noncomputable abbrev replayAdversary (K n m T : ℕ) (η q : ℝ) (G : Graph) (S : Strategy) :=
  sampledReplayStrategy K n m T (8*(G.length+1)^2+G.length+2) η q G S

end AdaptiveRefresh.Main.RAMImplementation


