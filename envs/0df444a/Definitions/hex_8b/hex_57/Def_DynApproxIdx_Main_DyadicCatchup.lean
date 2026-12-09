-- Prove2me | Definitions.hex_8b.hex_57.Def_DynApproxIdx_Main_DyadicCatchup
-- name    : DynApproxIdx_Main_DyadicCatchup
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:39:57.679979+00:00
-- url     : https://prove2.me/theorems/8b57e9f7-4948-57d3-99fe-488bbbee6cc0
-- title:
--   Online catch-up for pending block deletions
-- statement:
--   After n insertions a computable list of at most three blocks per binary-logarithmic level and two recent entries partitions the whole insertion prefix. Every selected block has already seen two complete successor blocks. The schedule forwards arbitrary query results in exact insertion order. During catch-up a fresh deletion takes effect immediately and each new insertion discharges one pending deletion. The construction emits at most one valid physical deletion per event, and its physical live set is exactly current when the pending budget is exhausted.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, fully dynamic errata trees via deletion-only blocks.

import Definitions.hex_6c.hex_da.Def_DynApproxIdx_Main_RangeReport
import Definitions.hex_06.hex_52.Def_DynApproxIdx_Main_DelayedDyadicCover

namespace DynApproxIdx.Main.DyadicCatchup

/-- A tick is an insertion anywhere in the collection. An erase event refers
to a fresh live identifier belonging to this particular block. -/
inductive Event
  | tick
  | erase (id : ℕ)

structure State where
  physical : Set ℕ
  pending : List ℕ

def visible (s : State) : Set ℕ := {i | i∈s.physical ∧ i∉s.pending}
def Inv (s : State) : Prop := s.pending.Nodup ∧ ∀ i∈s.pending, i∈s.physical

def command (s : State) : Event → List RROp
  | .erase i => [.del i]
  | .tick => (s.pending.take 1).map RROp.del

def step (s : State) : Event → State
  | .erase i => ⟨s.physical \ {i},s.pending⟩
  | .tick => match s.pending with
    | [] => s
    | i::is => ⟨s.physical \ {i},is⟩

def update (S : Set ℕ) : Event → Set ℕ
  | .tick => S
  | .erase i => S \ {i}

def valid (S : Set ℕ) : List Event → Prop
  | [] => True
  | e::es => (match e with | .tick => True | .erase i => i∈S) ∧ valid (update S e) es

def commands (s : State) : List Event → List RROp
  | [] => []
  | e::es => command s e ++ commands (step s e) es

def ticks : List Event → ℕ
  | [] => 0
  | .tick::es => ticks es + 1
  | .erase _::es => ticks es

end DynApproxIdx.Main.DyadicCatchup


