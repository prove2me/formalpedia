-- Prove2me | Definitions.hex_2a.hex_ca.Def_DynApproxIdx_Main_DynamicPairedErrataReduction
-- name    : DynApproxIdx_Main_DynamicPairedErrataReduction
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-17T22:51:50.309887+00:00
-- url     : https://prove2.me/theorems/2aca57d1-e0bd-51e7-91dd-59d7e36ffb73
-- title:
--   Static terminal lists, live paired points and delayed dyadic errata blocks
-- statement:
--   The specification interface for the dynamic paired approximate index. For each immutable record identifier, keep its left and right terminal-rank lists. For each fixed error allocation their Cartesian product defines the two-dimensional point ordinals, labelled by that record. A live set specifies which point ordinals are present. At each dyadic level, the insertion clock identifies complete, currently built, replayed, queried and resident blocks. A replay state separates physical records from pending deletions, and static-side contracts describe exact match ranges, multiplicity and lookup cost. Explicit symbolic resource profiles distinguish construction, storage, deletion, range search and reporting. These definitions provide the shared interface for the geometric reduction, scheduling, and resource proofs; they are not a word-RAM implementation.
-- source:
--   Charalampopoulos, Ellert, Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission, manuscript Section Dynamic k-Errata Trees: the fully dynamic and paired constructions and remark on replacing the static index (s7_dynamic_errata.tex, lines 75–229); deletion-only orthogonal range reporting Fact 8.3, p. 44 (PDF p. 46). Mission target: https://prove2.me/theorems/d73442f8-971f-4ed7-9736-fe40e304b3fc.

import Definitions.hex_6c.hex_da.Def_DynApproxIdx_Main_RangeReport
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Lattice
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.TakeDrop
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.Dedup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

-- agent-dynstatic-root/PairedStaticRectangles.check.lean
namespace DynApproxIdx.Main.PairedStaticRectangles

abbrev Ranks := ℕ → List ℕ

abbrev Interval := ℕ × ℕ

abbrev Point := ℕ × ℕ × ℕ

def In (a : Interval) (x : ℕ) : Prop := a.1 ≤ x ∧ x ≤ a.2

instance (a : Interval) (x : ℕ) : Decidable (In a x) := inferInstanceAs (Decidable (a.1 ≤ x ∧ x ≤ a.2))

def select (a : Interval) (xs : List ℕ) := xs.filter (fun x => decide (In a x))

def selected (qs : List Interval) (xs : List ℕ) := qs.flatMap fun a => select a xs

def crossFor (id : ℕ) (xs ys : List ℕ) : List Point :=
  xs.flatMap fun x => ys.map fun y => (x,y,id)

def points (ids : List ℕ) (left right : Ranks) : List Point :=
  ids.flatMap fun id => crossFor id (left id) (right id)

def livePoints (pts : List Point) (live : Set ℕ) : Set ℕ :=
  {i | ∃ p, pts[i]? = some p ∧ p.2.2 ∈ live}

def rectLabel (pts : List Point) (live : Set ℕ) (a b : Interval) (id : ℕ) : Prop :=
  ∃ i ∈ inRect pts (livePoints pts live) a.1 a.2 b.1 b.2,
    ∃ p, pts[i]? = some p ∧ p.2.2 = id

def sideHit (qs : List Interval) (xs : List ℕ) : Prop := ∃ x, x ∈ selected qs xs

def pairHit (pts : List Point) (live : Set ℕ) (qa qb : List Interval) (id : ℕ) : Prop :=
  ∃ a ∈ qa, ∃ b ∈ qb, rectLabel pts live a b id

def pointIDs (pts : List Point) (id : ℕ) : List ℕ :=
  (List.range pts.length).filter fun i => decide ((pts[i]?.map fun p => p.2.2) = some id)

def rectValues (pts : List Point) (live : Finset ℕ) (a b : Interval) : List ℕ :=
  (pts.filter fun p => decide (p.2.2 ∈ live ∧ In a p.1 ∧ In b p.2.1)).map (fun p => p.2.2)

def allValues (pts : List Point) (live : Finset ℕ) (qa qb : List Interval) : List ℕ :=
  qa.flatMap fun a => qb.flatMap fun b => rectValues pts live a b

def pickedIndices {α : Type} (xs : List α) (p : α → Bool) : List ℕ :=
  (List.range xs.length).filter fun i => (xs[i]?.map p).getD false

end DynApproxIdx.Main.PairedStaticRectangles

-- agent-dynstatic-update/DeletionReconcile.lean
namespace DynApproxIdx.Main.ErrataRebuild

inductive Action where
  | insertionTick
  | erase (id : ℕ)
  | idle

structure State where
  physical : Finset ℕ
  pending : List ℕ
  reference : Finset ℕ

noncomputable def initial (members early : Finset ℕ) : State := ⟨members, early.toList, members \ early⟩

def step (s : State) : Action → State
  | .insertionTick =>
      match s.pending with
      | [] => s
      | id::rest => {s with physical := s.physical.erase id, pending := rest}
  | .erase id => {s with physical := s.physical.erase id, reference := s.reference.erase id}
  | .idle => s

def run (s : State) : List Action → State
  | [] => s
  | a::as => run (step s a) as

def Valid (s : State) : List Action → Prop
  | [] => True
  | a::as => (match a with | .erase id => id ∈ s.reference | _ => True) ∧ Valid (step s a) as

def Invariant (s : State) : Prop :=
  s.pending.Nodup ∧ s.pending.toFinset ⊆ s.physical ∧
    s.reference = s.physical \ s.pending.toFinset

def ticks : List Action → ℕ
  | [] => 0
  | .insertionTick::as => 1+ticks as
  | _::as => ticks as

def erased : List Action → Finset ℕ
  | [] => ∅
  | .erase id::as => insert id (erased as)
  | _::as => erased as

end DynApproxIdx.Main.ErrataRebuild

-- agent-dynstatic-update/ResumableBlocks.lean
namespace DynApproxIdx.Main.ErrataRebuild

def buildDuring {Builder : Type} (advance : Builder → Builder) (quota : ℕ)
    (s : Builder) : List Action → Builder
  | [] => s
  | .insertionTick::as => buildDuring advance quota (advance^[quota] s) as
  | _::as => buildDuring advance quota s as

def target (s : State) : Action → Option ℕ
  | .insertionTick => s.pending.head?
  | .erase id => some id
  | .idle => none

def replayBlock {Backend : Type} (erase : Backend → ℕ → Backend)
    (s : State) (backend : Backend) : List Action → Backend
  | [] => backend
  | a::as => replayBlock erase (step s a) ((target s a).elim backend (erase backend)) as

end DynApproxIdx.Main.ErrataRebuild

-- agent-dynstatic-anchor/DelayedDyadicCover.lean
namespace DynApproxIdx.Main.DelayedDyadicCover

abbrev Block := ℕ × ℕ

def size (level : ℕ) : ℕ := 2^level

def frontierRank (n : ℕ) : ℕ → ℕ
  | 0 => n
  | l+1 => n / size (l+1) - 2

def frontier (n level : ℕ) : ℕ := frontierRank n level * size level

def startRank (n l : ℕ) := 2 * frontierRank n (l+1)

def blocksAt (n l : ℕ) : List Block :=
  (List.range' (startRank n l) (frontierRank n l - startRank n l)).map (fun b => (l,b))

def coverFrom (n : ℕ) : ℕ → ℕ → List Block
  | 0, _ => []
  | fuel+1, l => blocksAt n l ++ coverFrom n fuel (l+1)

def cover (n : ℕ) := coverFrom n (Nat.clog 2 (n+1)) 0

def Contains (b : Block) (a : ℕ) : Prop := a / size b.1 = b.2

end DynApproxIdx.Main.DelayedDyadicCover

-- agent-dynstatic-anchor/BuildReplaySchedule.lean
namespace DynApproxIdx.Main.DelayedDyadicCover

def phaseStart (b : Block) (phase : ℕ) : ℕ := (b.2 + phase) * size b.1

def phaseSlots (n : ℕ) (b : Block) (phase : ℕ) : ℕ := min (size b.1) (n - phaseStart b phase)

def building (b : Block) (n : ℕ) : Prop := phaseStart b 1 ≤ n ∧ n < phaseStart b 2

def replaying (b : Block) (n : ℕ) : Prop := phaseStart b 2 ≤ n ∧ n < phaseStart b 3

def remainingBuild {Task : Type} (n : ℕ) (b : Block) (unit : ℕ) (plan : List Task) : List Task :=
  plan.drop (unit * phaseSlots n b 1)

def remainingReplay {Id : Type} (n : ℕ) (b : Block) (queued : List Id) : List Id :=
  queued.drop (phaseSlots n b 2)

end DynApproxIdx.Main.DelayedDyadicCover

-- agent-dynstatic-anchor/ResidentBlocks.lean
namespace DynApproxIdx.Main.DelayedDyadicCover

def residentOrdinals (n l : ℕ) : List ℕ :=
  List.range' (startRank n l) (n / size l + 1 - startRank n l)

end DynApproxIdx.Main.DelayedDyadicCover

-- agent-dynstatic-update/DyadicBlockIntegration.lean
namespace DynApproxIdx.Main.ErrataRebuild

open DelayedDyadicCover

def actionClock (n : ℕ) : Action → ℕ
  | .insertionTick => n + 1
  | _ => n

def actionsAt (keep : ℕ → Prop) [DecidablePred keep] (clock : ℕ) : List Action → List Action
  | [] => []
  | a::as =>
      let rest := actionsAt keep (actionClock clock a) as
      if keep clock then a::rest else rest

def phaseActions (b : Block) (phase : ℕ) (history : List Action) : List Action :=
  actionsAt (fun clock => phaseStart b phase ≤ clock ∧ clock < phaseStart b (phase+1)) 0 history

def blockHistory (members : Finset ℕ) : List Action → List Action
  | [] => []
  | .erase id::as => (if id ∈ members then .erase id else .idle)::blockHistory members as
  | a::as => a::blockHistory members as

def queuedErasures (members : Finset ℕ) (b : Block) (history : List Action) : Finset ℕ :=
  erased (actionsAt (fun n => n < phaseStart b 2) 0 (blockHistory members history))

def directAfterReplay (members : Finset ℕ) (b : Block) (history : List Action) : List Action :=
  actionsAt (fun n => phaseStart b 3 ≤ n) 0 (blockHistory members history)

def replayActions (members : Finset ℕ) (b : Block) (history : List Action) : List Action :=
  phaseActions b 2 (blockHistory members history)

noncomputable def replayStart (members : Finset ℕ) (b : Block) (history : List Action) : State :=
  initial members (queuedErasures members b history)

end DynApproxIdx.Main.ErrataRebuild

-- agent-dynstatic-root/PairedPointReplay.lean
namespace DynApproxIdx.Main.PairedStaticRectangles

open ErrataRebuild

def eraseLabel (pts : List Point) (present : Set ℕ) (id : ℕ) : Set ℕ :=
    ((pointIDs pts id).map RROp.del).foldl (fun S o => o.apply S) present

def pointOpLog (pts : List Point) (s : State) : List Action → List RROp
  | [] => []
  | a::as => ((target s a).elim [] (fun id => (pointIDs pts id).map RROp.del)) ++
      pointOpLog pts (step s a) as

end DynApproxIdx.Main.PairedStaticRectangles

-- agent-dynstatic-root/SelectedPairedBlock.lean
namespace DynApproxIdx.Main.PairedStaticRectangles

open ErrataRebuild DelayedDyadicCover

end DynApproxIdx.Main.PairedStaticRectangles

-- agent-dynstatic-query/CatalogQuery.lean
open scoped BigOperators

namespace DynApproxIdx.Main.DynamicPairedQuery

variable {Id : Type} [DecidableEq Id]

structure Partition (live : Finset Id) (catalogs : List (Finset Id)) : Prop where
  covers : ∀ x, x ∈ live ↔ ∃ b ∈ catalogs, x ∈ b
  disjoint : catalogs.Pairwise Disjoint

structure StaticReport (matchId : Id → Prop) (b : Finset Id)
    (head unit : Nat) (out : List Id) (cost : Nat) : Prop where
  nodup : out.Nodup
  exactSet : ∀ x, x ∈ out ↔ x ∈ b ∧ matchId x
  charged : cost ≤ head + unit*out.length

structure StaticMultireport (matchId : Id → Prop) (b : Finset Id)
    (limit head unit : Nat) (out : List Id) (cost : Nat) : Prop where
  exactSet : ∀ x, x ∈ out ↔ x ∈ b ∧ matchId x
  perId : ∀ x, out.count x ≤ limit
  charged : cost ≤ head + unit*out.length

def raw (catalogs : List (Finset Id)) (k : Nat)
    (out : Nat → Finset Id → List Id) : List Id :=
  (List.range (k+1)).flatMap (fun i => catalogs.flatMap (out i))

structure StaticWitness (matchId : Id → Prop) (b : Finset Id) (ans : Option Id) : Prop where
  sound : ∀ x, ans = some x → x ∈ b ∧ matchId x
  empty : ans = none ↔ ∀ x ∈ b, ¬ matchId x

def firstHit (catalogs : List (Finset Id)) (k : Nat)
    (probe : Nat → Finset Id → Option Id) : Option Id :=
  (List.range (k+1)).findSome? (fun i => catalogs.findSome? (probe i))

end DynApproxIdx.Main.DynamicPairedQuery

-- agent-dynstatic-anchor/CoverPartition.lean
namespace DynApproxIdx.Main.DelayedDyadicCover

variable {Id : Type} [DecidableEq Id]

instance decidableContains (b : Block) (a : ℕ) : Decidable (Contains b a) :=
  inferInstanceAs (Decidable (a / size b.1 = b.2))

def liveCatalogs (n : ℕ) (live : Finset Id) (ordinal : Id → ℕ) : List (Finset Id) :=
  (cover n).map (fun b => live.filter (fun id => Contains b (ordinal id)))

end DynApproxIdx.Main.DelayedDyadicCover

-- agent-dynstatic-query/PairedCatalogQuery.lean
namespace DynApproxIdx.Main.DynamicPairedQuery

open PairedStaticRectangles (Ranks Interval sideHit selected points allValues)

structure StaticSide where
  ranks : ℕ → Ranks
  ranges : ℕ → List Interval
  lookup : ℕ → ℕ

structure StaticShard where
  ids : List ℕ
  left : StaticSide
  right : StaticSide

structure SideContract (ids : List ℕ) (k : ℕ) (side : StaticSide)
    (dist query rangeBound multiplicity : ℕ → ℕ) : Prop where
  exactSet : ∀ i ≤ k, ∀ id ∈ ids, sideHit (side.ranges i) (side.ranks i id) ↔ dist id ≤ i
  counts : ∀ i ≤ k, ∀ id ∈ ids, (selected (side.ranges i) (side.ranks i id)).length ≤ multiplicity i
  lookup : ∀ i ≤ k, side.lookup i ≤ query i
  ranges : ∀ i ≤ k, (side.ranges i).length ≤ rangeBound i

def crossedOutput (catalog : Finset ℕ → StaticShard) (k i : ℕ) (live : Finset ℕ) : List ℕ :=
  let shard := catalog live
  allValues (points shard.ids (shard.left.ranks i) (shard.right.ranks (k-i))) live
    (shard.left.ranges i) (shard.right.ranges (k-i))

def crossedCost (catalog : Finset ℕ → StaticShard) (rect unit k i : ℕ) (live : Finset ℕ) : ℕ :=
  let shard := catalog live
  shard.left.lookup i + shard.right.lookup (k-i) +
    rect*((shard.left.ranges i).length*(shard.right.ranges (k-i)).length) +
    unit*(crossedOutput catalog k i live).length

def budgetHead (queryL queryR rangeL rangeR : ℕ → ℕ) (rect k i : ℕ) : ℕ :=
  queryL i + queryR (k-i) + rect*(rangeL i*rangeR (k-i))

def oracleLabels (pts : List PairedStaticRectangles.Point) (qa qb : List Interval)
    (report : Interval → Interval → List ℕ) : List ℕ :=
  qa.flatMap fun a => qb.flatMap fun b =>
    ((report a b).filterMap fun i => pts[i]?).map fun p => p.2.2

def crossedOracleOutput (catalog : Finset ℕ → StaticShard)
    (report : ℕ → Finset ℕ → Interval → Interval → List ℕ) (k i : ℕ) (live : Finset ℕ) : List ℕ :=
  let shard := catalog live
  oracleLabels (points shard.ids (shard.left.ranks i) (shard.right.ranks (k-i)))
    (shard.left.ranges i) (shard.right.ranges (k-i)) (report i live)

end DynApproxIdx.Main.DynamicPairedQuery

-- agent-dynstatic-query/PairedCoverQuery.lean
namespace DynApproxIdx.Main.DynamicPairedQuery

open DelayedDyadicCover (liveCatalogs)

end DynApproxIdx.Main.DynamicPairedQuery

-- agent-dynstatic-resources/PairedResources.lean
namespace DynApproxIdx.Main.PairedResources

noncomputable def F (c L : ℝ) (k : ℕ) := (c*L)^k / (k.factorial : ℝ)

def terminalIncidences {α : Type*} (terminals : List α) (ranges : List (α → Bool)) : List α :=
  ranges.flatMap (fun r => terminals.filter r)

def rectangleIncidences {α β : Type*} (left : List α) (right : List β)
    (rows : List (α → Bool)) (cols : List (β → Bool)) : List (α × β) :=
  rows.flatMap fun r => cols.flatMap fun c => (left.filter r).product (right.filter c)

def duplicates (edit : Bool) (k : ℕ) : ℕ := if edit then 3^k else 1

end DynApproxIdx.Main.PairedResources

-- agent-dynstatic-resources/GlobalPairedResources.lean
namespace DynApproxIdx.Main.PairedResources

structure StaticProfile where
  build : ℕ → ℝ
  storage : ℕ → ℝ
  query : ℕ → ℝ
  copies : ℕ → ℝ
  ranges : ℕ → ℝ
  buildPoint : ℝ
  storePoint : ℝ
  erasePoint : ℝ
  testRectangle : ℝ

def splitCharge (side copies : ℕ → ℝ) (unit : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), (side i + side (k-i) + unit * (copies i * copies (k-i)))

def buildCharge (data : StaticProfile) (k : ℕ) : ℝ :=
  splitCharge data.build data.copies data.buildPoint k

def spaceCharge (data : StaticProfile) (k : ℕ) : ℝ :=
  splitCharge data.storage data.copies data.storePoint k

def deleteCharge (data : StaticProfile) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k+1), data.erasePoint * (data.copies i * data.copies (k-i))

def queryCharge (data : StaticProfile) (k : ℕ) : ℝ :=
  splitCharge data.query data.ranges data.testRectangle k

def levels (N : ℕ) : ℕ := Nat.log 2 N+1

def blockLength (j : ℕ) : ℕ := 2^j

end DynApproxIdx.Main.PairedResources


