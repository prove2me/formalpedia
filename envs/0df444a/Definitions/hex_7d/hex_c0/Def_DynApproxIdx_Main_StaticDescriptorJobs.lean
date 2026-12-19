-- Prove2me | Definitions.hex_7d.hex_c0.Def_DynApproxIdx_Main_StaticDescriptorJobs
-- name    : DynApproxIdx_Main_StaticDescriptorJobs
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T13:43:10.110145+00:00
-- url     : https://prove2.me/theorems/7dc0bee6-e240-5751-8e26-72f5dfe59884
-- title:
--   Descriptor jobs and provisional label storage in the static errata construction
-- statement:
--   Implement the two uniform routines and a shared heap invariant for every nonempty staged input. The node visit must emit the descriptor-based child blocks in traversal order under the nonterminal bucket bound, with cost polynomial in binary depth per row. On an empty queue the closing routine must encode the graph and place the raw labels in the temporary region, satisfying Pending including its address, register and blank-space conditions. The parent handles agreement with the abstract expansion and final label relocation.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_d7.hex_62.Def_DynApproxIdx_Main_StaticNodeConstruction
import Definitions.hex_9c.hex_34.Def_DynApproxIdx_Main_StaticDescriptorCorrections
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule.Physical
open DynBrooks (Config)
open ErrataBuckets ErrataCosts WeightedGroups GroupRouting NextLetter DescLCE
open Dispatch
open StaticErrataOracleIndex.Build (At Cost Staged Queued base)

/-- The two outgoing blocks for a visited outer piece, using the actual
descriptor corrections, followed by the uncorrected rows in stable order. -/
def Pack (edit : Bool) (C : Corpus) (prev : Indexer) (db : List Entry)
    (piece : Piece) (out : Dispatch.Nodes) : Prop :=
  let src := wordAt C
  ∃ (R : Desc) (rows : List (ℕ × Desc)), Desc.Valid src R ∧
    Desc.word src R = Fast.ref db ∧ (∀ x ∈ rows, Desc.Valid src x.2) ∧
    rowWords src rows = pieceRows (Fast.groups db) piece ∧
    out = prev (rowWords src (expandD edit src R rows)) ++ prev (rowWords src rows)

/-- Only pieces actually visited by the weighted traversal need descriptors. -/
def Produced (edit : Bool) (C : Corpus) (prev next : Indexer) (db : List Entry) :
    Tree → Dispatch.Nodes → Prop
  | .empty,out => Pack edit C prev db (.sub .empty) out
  | .node a i b,out =>
    ∃ allRows pivot left right,
      Pack edit C prev db (.sub (.node a i b)) allRows ∧
      Pack edit C prev db (.one i) pivot ∧
      Produced edit C prev next db a left ∧ Produced edit C prev next db b right ∧
      out = allRows ++ pivot ++ oleaf prev next db i ++ left ++ right

def Children (edit : Bool) (C : Corpus) : Job → List Job → Prop
  | (_,0,_),out => out=[]
  | (0,_+1,_),out => out=[]
  | (f+1,k+1,db),out =>
    ∃ nodes, Produced edit C (emit 1 k) (emit f (k+1)) db (S2.routeTree (Fast.groups db)) nodes ∧
      out = (nodes.map (spawn f k)).filter active

/-- The ordinary equal-depth bins are light. The terminal bin uses a second tree. -/
def Light (rows : List Entry) : Prop :=
  ∀ i ∈ weights (Fast.groups rows), i.1 < (Fast.ref rows).length →
    2*i.2 ≤ mass (weights (Fast.groups rows))

def temp (w : ℕ) := 3 * base w / 2

/-- Before the destructive final copy, labels are still at the work address. -/
structure Pending (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary)
    {w : ℕ} (x : Config w) : Prop where
  num : Reg x 40 N
  one : Reg x 44 1
  zero : Reg x 45 0
  dest : Reg x 46 (firstId w N k edit C db)
  source : Reg x 53 (temp w)
  count : Reg x 55 (imageSize edit k C db)
  root : Reg x 58 (rootAddress w N k edit C db)
  room : firstId w N k edit C db ≤ base w + 2^(w-4)
  catalogue : ∃ xs, Encoded w N k edit C db xs ∧ RankRAM.Tape x.mem (firstCell w db) xs
  ids : RankRAM.Tape x.mem (temp w) (Fast.labels edit k (entries C db))
  blank : ∀ j, cursor w N k edit C db ≤ j → j < 2^(w-1) →
    (j < temp w ∨ temp w + imageSize edit k C db ≤ j) → x.mem j=0

variable {w : ℕ}

structure Steps (body close : OracleProgram) (P : OracleProgram)
    (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary)
    (b f : ℕ) (x : Config w) (I : State w) : Prop where
  seed : ∀ y : Config w, Queued N k edit C db x y → I [] [root (k,entries C db)] y.mem
  keep : ∀ {prefix' todo} {m z : Heap w}, I prefix' todo m →
    (∀ i, i≠28 → z i=m i) → I prefix' todo z
  visit : StaticErrataOracleIndex.Build.At P 74 body → ∀ (prev : List Key) (j : Job) (todo : List Job) (y : Config w),
    y.pc=74 → Opened y j todo → I prev (j::todo) y.mem → Light j.2.2 →
    ∃ z children, Children edit C j children ∧ Cost P C y z (b*(Fast.depth N)^f*j.2.2.length) ∧
      z.pc=74+body.length ∧ Queue z (children ++ todo) ∧ I (prev++[j.2]) (children ++ todo) z.mem
  finish : StaticErrataOracleIndex.Build.At P (endPC 71 body) close →
    ∀ y : Config w, y.pc=endPC 71 body → Queue y [] →
    I (graph edit k (entries C db)) [] y.mem →
    ∃ z, Cost P C y z (b*quota N k edit C db*(Fast.depth N)^f) ∧
      z.pc=endPC 71 body+close.length ∧ Pending N k edit C db z

def Builder (body close : OracleProgram) (d b f : ℕ) :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db → db ≠ [] →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ (P : OracleProgram) (x : Config w), Staged N k edit C db 42 x →
      ∃ I, Steps body close P N k edit C db b f x I
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule.Physical


