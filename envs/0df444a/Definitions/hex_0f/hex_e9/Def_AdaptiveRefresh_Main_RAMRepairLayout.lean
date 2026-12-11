-- Prove2me | Definitions.hex_0f.hex_e9.Def_AdaptiveRefresh_Main_RAMRepairLayout
-- name    : AdaptiveRefresh_Main_RAMRepairLayout
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-11T22:30:34.5595+00:00
-- url     : https://prove2.me/theorems/0fe93d65-9cef-53f8-bfbd-3fd56dc924f0
-- title:
--   Instruction layout and control of a sampled RAM repair
-- statement:
--   Names the instruction blocks, rank-collector protocol and control decisions used in the sampled repair proof.

import Definitions.hex_6d.hex_87.Def_AdaptiveRefresh_Main_RAMRepairTrace

open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

/-- Deterministic work chosen before reading the next tape entry. -/
inductive CounterControl (n : ℕ) where
  | idle
  | stop
  | sample (edge : Edge) (rest : Graph)
  | refresh (vertex : Fin n) (isCounter : Bool) (deletion : Option ℕ)

def decodeDeleteCommand (cmd : List ℕ) : Option ℕ :=
  match cmd with
  | [1, id] => some id
  | _ => none

def decodeDeleteResponse (out : EncodedUpdate) : Option ℕ :=
  if out.2.length = 0 then decodeDeleteCommand out.1 else none

def counterStrategyInput {n : ℕ} (s : RefreshState n) : History :=
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun e => [e.id, e.u, e.v]),
    s.history.2.1 ++ s.H.map Edge.weight, s.history.2.2)

noncomputable def counterControl {n : ℕ} (Δ η : ℝ) (t : ℕ)
    (s : RefreshState n) (command : Option ℕ) : CounterControl n :=
  if s.stopped then .idle else
    match s.pending with
    | e :: es => .sample e es
    | [] =>
      match counterChoice Δ false s with
      | some u => .refresh u true none
      | none =>
        match degreeChoice η Δ s with
        | some u => .refresh u false none
        | none =>
          if t ≤ s.deletions then .stop else
            match command with
            | none => .stop
            | some id =>
              match s.live.find? (fun e => e.id = id) with
              | none => .stop
              | some e => if hu : e.u < n then .refresh ⟨e.u, hu⟩ false (some id) else .stop

namespace BudgetAdjacency

noncomputable def counterRunControl (K m : ℕ) {n : ℕ} (G : Graph) (η : ℝ) (t : ℕ)
    (S : Strategy) (i : ℕ) (ω : ℕ → ℝ) : CounterControl n :=
  let s := budgetRefreshRun K m n G η t false S ω i
  counterControl (initialMaxDegree n G) η t s (decodeDeleteResponse (S (counterStrategyInput s)))

end BudgetAdjacency

namespace GuardedGapCollector

/-- The exact number of draws made by the guarded sampler. -/
noncomputable def draws (q : ℝ) (ω : ℕ → ℝ) (start length : ℕ) : ℕ :=
  if hz : length = 0 then 0
  else
    let g := geometricGap q (ω start) length
    if hg : g < length then
      1 + draws q ω (start+1) (length-g-1)
    else 1
termination_by length
decreasing_by omega

end GuardedGapCollector

namespace CoupledInput

variable (e : CoupledInput)

noncomputable abbrev step := onlineStep e.P e.n e.m 0 e.T e.η e.G true e.S e.ram

def refPacket {n : ℕ} (s : RefreshState n) : History :=
  (s.history.1 ++ [s.H.length] ++ s.H.flatMap (fun z => [z.id,z.u,z.v]),
   s.history.2.1 ++ s.H.map Edge.weight,s.history.2.2)

end CoupledInput

def arithmeticAt (offset : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := offset + s.pc}

def budgetRAMFront (K : ℕ) (sampled : OnlineProgram) : OnlineProgram :=
  exactEntryPrefix K ++ exactStorageOnlineProgram.map (OnlinePlacement.relocateOnline 143) ++ sampled

def sampledBatchPost (withEdges : Bool) (G incidentEdges : Graph) (edges ranks : List ℕ) : Prop :=
  if withEdges then edges.length = ranks.length ∧
    edges.map (fun i => G.getD i ⟨0,0,0,0⟩) = ranks.map (fun r => incidentEdges.getD r ⟨0,0,0,0⟩)
  else edges.length = ranks.length

def withDrawTrace (flag : Bool) (trace post : Prop) : Prop :=
  if flag then trace ∧ post else post

/-- Swap-pop deletion at slot `hole` of a list of dense indices `H`. -/
def swapPopAt (H : List ℕ) (hole : ℕ) : List ℕ :=
  (List.range (H.length - 1)).map fun k =>
    H.getD (if k = hole then H.length - 1 else k) 0

def repairBefore544 (K : ℕ) : OnlineProgram :=
  heapInitFront K [] ++
  repairChoiceCode.map (OnlineInstruction.core ∘ relocateArithmetic 532) ++
  [.core (.jump 544), .core (.jump 544), .core (.jump 1270)]

def repairBefore545 (K : ℕ) : OnlineProgram :=
  repairBefore544 K ++ [.core (.natAdd 150 10 0)]

def repairBefore643 (K : ℕ) : OnlineProgram :=
  repairBefore545 K ++ counterContractCode.map (OnlinePlacement.relocateOnline 545)

def repairBefore681 (K : ℕ) : OnlineProgram :=
  repairBefore643 K ++ refreshPrepCode.map (OnlineInstruction.core ∘ relocateArithmetic 643)

def repairCode681 : List ArithmeticInstruction :=
  [.realConst 40 1, .realSub 40 40 131, .jump 155]

def repairBefore684 (K : ℕ) : OnlineProgram :=
  repairBefore681 K ++ repairCode681.map (OnlineInstruction.core ∘ relocateArithmetic 681)

def repairBefore934 (K : ℕ) : OnlineProgram :=
  repairBefore684 K ++ (vertexRefreshProgram []).map (OnlinePlacement.relocateOnline 684)

def repairBefore935 (K : ℕ) : OnlineProgram :=
  repairBefore934 K ++ [.core (.natAdd 10 150 0)]

def repairSuffix935 : OnlineProgram :=
  [.core (.jump 532)] ++ yieldSubroutine

end AdaptiveRefresh.Main.RAMImplementation


