-- Prove2me | Definitions.hex_3e.hex_88.Def_DynApproxIdx_Main_OnlineReplayController
-- name    : DynApproxIdx_Main_OnlineReplayController
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:54:15.31799+00:00
-- url     : https://prove2.me/theorems/3e8835c8-12d5-5e49-9a65-9131977c1790
-- title:
--   An online three-role controller for FIFO rebuilding
-- statement:
--   The prefix fold processes each external operation once, issues its FIFO batch, and rotates three fixed machine roles at a phase boundary. A reverse chronological edit log names the next frozen snapshot. Absolute phase numbers and full source histories appear only in the verification state. The invariant records the live transcript, the already-issued background jobs and the exact local phase and text state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Appendix A, scheduling and lifetime of the two active copies and the copy being retired.

import Definitions.hex_e3.hex_22.Def_DynApproxIdx_Main_DeferredFIFO
import Definitions.hex_6e.hex_55.Def_DynApproxIdx_Main_SnapshotMerge

namespace DynApproxIdx.Main

/-- Roles of the three persistent source memory banks; the retired bank is
empty when it is next assigned to the background role. -/
structure ReplayRoles where
  live : Fin 3
  background : Fin 3
  retired : Fin 3

def ReplayRoles.rotate (s : ReplayRoles) : ReplayRoles := ⟨s.background,s.retired,s.live⟩

def ReplayRoles.distinct (s : ReplayRoles) : Prop :=
  s.live ≠ s.background ∧ s.background ≠ s.retired ∧ s.retired ≠ s.live

/-- A new frozen snapshot is named by an older immutable text and its completed
edit log. The evaluator is the balanced forward scan. A driver may run its passes
incrementally before the first nonzero replay quota. -/
structure FrozenTask where
  base : List ℕ
  logRev : List Op

def FrozenTask.view (s : FrozenTask) := TextScan.materialize s.base s.logRev.reverse

/-- Hardware-facing state uses phase age and three rotating roles. No absolute
operation number or unbounded lane tag is stored. The reverse log supports
constant-time arrival, independently of the destructive pending-edit queue. -/
structure ReplayController where
  roles : ReplayRoles
  frozen : FrozenTask
  baseSize : ℕ
  baseLength : ℕ
  textLength : ℕ
  age : ℕ
  queue : DeferredQueue
  logRev : List Op

def ReplayController.initial (k : ℕ) : ReplayController :=
  ⟨⟨0,1,2⟩,⟨[],[]⟩,2^k,0,0,0,⟨0,[]⟩,[]⟩

def ReplayController.quota (s : ReplayController) (cap : ℕ) : ℕ :=
  if (phaseLength s.baseSize+1)/2 ≤ s.age+1 then cap else 0

def ReplayController.switches (s : ReplayController) : Bool :=
  decide (phaseLength s.baseSize ≤ s.age+1)

def ReplayController.issue (s : ReplayController) (k cap : ℕ) (o : Op) : List Op :=
  if s.quota cap = 0 then []
  else s.queue.issue k s.frozen.view (s.quota cap) (releasedEdit (some o))

def ReplayController.advance (s : ReplayController) (k cap : ℕ) (o : Op) : ReplayController :=
  let n := TextScan.nextLength s.textLength o
  let edits := releasedEdit (some o)
  let logRev := edits ++ s.logRev
  if s.switches then
    ⟨s.roles.rotate, ⟨s.frozen.view,logRev⟩,max n (2^k),n,n,0,⟨0,[]⟩,[]⟩
  else
    { s with
      textLength := n
      age := s.age+1
      logRev := logRev
      queue := s.queue.next (s.baseSize + (s.baseSize-s.baseLength)) (s.quota cap) edits }

/-- Ghost traces for checking the command stream. The hardware-facing transition
above is independent of these histories. -/
structure ReplayGhost where
  live : List Op
  background : List Op

def replayInitial (k : ℕ) : ReplayController × ReplayGhost :=
  ⟨.initial k,⟨snapshotScript k [],[]⟩⟩

def replayTransition (k cap : ℕ) (s : ReplayController × ReplayGhost) (o : Op) :
    ReplayController × ReplayGhost :=
  let issued := s.2.background ++ s.1.issue k cap o
  (s.1.advance k cap o, if s.1.switches then ⟨issued,[]⟩ else ⟨s.2.live++[o],issued⟩)

/-- One online run over the given operation prefix. Each external operation is
given to this transition once, in chronological order. -/
def onlineReplay (k cap : ℕ) (σ : List Op) (n : ℕ) : ReplayController × ReplayGhost :=
  (σ.take n).foldl (replayTransition k cap) (replayInitial k)

/-- The state invariant, indexed by the two canonical phase boundaries. It
also records the meaning of the separate log for the next snapshot. -/
structure ControllerMatches (k : ℕ) (σ : List Op) (cap i u v : ℕ)
    (s : ReplayController) (g : ReplayGhost) : Prop where
  ordered : u ≤ v
  started : v ≤ i
  beforeEnd : i-v < phaseLength (prefixSize k σ v)
  distinct : s.roles.distinct
  frozen : s.frozen.view = textAt σ v
  baseSize : s.baseSize = prefixSize k σ v
  baseLength : s.baseLength = (textAt σ v).length
  textLength : s.textLength = (textAt σ i).length
  logMeaning : s.logRev.reverse.foldl (fun t o => o.apply t) s.frozen.view = textAt σ i
  age : s.age = i-v
  queue : s.queue = deferredQueue k σ v cap (i-v)
  live : g.live = copyScript k σ u v (i-u)
  background : g.background = (replayQueues k σ v cap (i-v)).1

end DynApproxIdx.Main


