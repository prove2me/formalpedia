-- Prove2me | Definitions.hex_d7.hex_62.Def_DynApproxIdx_Main_StaticNodeConstruction
-- name    : DynApproxIdx_Main_StaticNodeConstruction
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T12:55:08.969788+00:00
-- url     : https://prove2.me/theorems/d7620b6d-8bec-52ac-a3c0-ae53b7e808c1
-- title:
--   Single-node construction and final placement for the static errata graph
-- statement:
--   For a nonempty staged dictionary, implement one visit to a queued dictionary node and the final placement of the graph and labels. Give one uniform pair of oracle programs for both metrics and all admissible budgets. Supply a heap invariant relating visited dictionaries, the pending queue and stored records. The visit routine must enqueue the specified immediate children in order and cost at most a fixed polynomial in binary depth per row. The final routine must resolve the references, place the graph and raw label vector, and leave the specified blank suffix. Queue dispatch, global cost accounting, empty input and conversion to terminal label pointers are handled separately.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_36.hex_69.Def_DynApproxIdx_Main_StaticBuildGraph
set_option autoImplicit false

-- DispatchRouterBlock
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
open MajorityReference EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
open MajorityReference EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
open MajorityReference EqualDepth
def Bounded (w : ℕ) (xs : List ℕ) := ∀ x ∈ xs, x < 2^w
variable {v u : List ℕ} {a s : ℕ} {Q R : Heap w → Prop}
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
open MajorityReference EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config Instr)
open Native RankRAM
variable {w : ℕ} {P : OracleProgram} {C : Corpus} {x y z : Config w} {i j r p q n d : ℕ}
open Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting
variable {b exit yes no : ℕ}
open StaticRank S2 S2b PairedStaticRectangles
open ErrataCosts DescLCE
open MajorityReference EqualDepth
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- NodePos
section
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open Fast ErrataBuckets
variable {K base k : ℕ} {xs : Nodes} {x : Key}
def extent (K : ℕ) (x : Key) := nodeSpace K x.1 x.2.length
def spanWords (K : ℕ) (xs : Nodes) := (xs.map (extent K)).sum
def beforeKey (x : Key) : Nodes → Nodes
  | [] => []
  | a::as => if x = a then [] else a::beforeKey x as
def nodePos (K base : ℕ) (xs : Nodes) (x : Key) :=
  if x.2 = [] then base+1 else base+2+spanWords K (beforeKey x xs)+1
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
end

-- GraphTape
section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Dispatch Fast
open StaticErrataOracleIndex.Build (base)
variable {w N a k lo : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool}
def firstCell (w : ℕ) (db : Dictionary) := base w+64*(db.length+1)
def catSize (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) :=
  catalogueSpace (volume N) (graph edit k (entries C db))
def firstId (w N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) :=
  firstCell w db + catSize N k edit C db
def cursor (w N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) :=
  firstId w N k edit C db + imageSize edit k C db + 1 + imageSize edit k C db
def rootAddress (w N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) :=
  nodePos (volume N) (firstCell w db) (graph edit k (entries C db)) (k,entries C db)
def Encoded (w N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) (xs : List ℕ) :=
  xs.length = catSize N k edit C db ∧ Dispatch.Bounded w xs ∧
  ∀ x : Config w, RankRAM.Tape x.mem (firstCell w db) xs →
    Nodes N k (cursor w N k edit C db) (rootAddress w N k edit C db) edit C db x
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- RawImage
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Dispatch Fast
open StaticErrataOracleIndex.Build (base Cost)
variable {w N a k : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool} {P : OracleProgram} {x : Config w}
structure RawImage (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) (x : Config w) : Prop where
  num : Reg x 40 N
  one : Reg x 44 1
  zero : Reg x 45 0
  start : Reg x 53 (firstId w N k edit C db)
  count : Reg x 55 (imageSize edit k C db)
  root : Reg x 58 (rootAddress w N k edit C db)
  catalogue : ∃ xs, Encoded w N k edit C db xs ∧ RankRAM.Tape x.mem (firstCell w db) xs
  ids : RankRAM.Tape x.mem (firstId w N k edit C db) (labels edit k (entries C db))
  blank : ∀ j, cursor w N k edit C db ≤ j → j < 2^(w-1) → x.mem j=0
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
end

-- JobForest
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open Dispatch Fast ErrataBuckets WeightedGroups GroupRouting
abbrev Job := ℕ × Key
def root (key : Key) : Job := (depth key.2.length,key)
def emit (f i : ℕ) (rows : List Entry) : Dispatch.Nodes :=
  if f=0 ∨ rows=[] then [] else [(i,rows)]
def spawn (f k : ℕ) (key : Key) : Job := if key.1=k then root key else (f,key)
def jobs (edit : Bool) : Job → List Job
  | (_,0,_) => []
  | (0,_+1,_) => []
  | (f+1,k+1,db) => (oplan edit (emit 1 k) (emit f (k+1)) db).map (spawn f k)
def Live (job : Job) := job.2.2 ≠ [] ∧ (job.2.1 = 0 ∨ 0 < job.1)
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end

-- JobQueue
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open DynBrooks (Config)
open Dispatch Fast ErrataBuckets
open StaticErrataOracleIndex.Build (base)
def active (j : Job) : Bool := !j.2.2.isEmpty && (decide (j.2.1 = 0) || decide (0 < j.1))
def expand (edit : Bool) (j : Job) := (jobs edit j).filter active
def chain {w : ℕ} (m : Heap w) : ℕ → List Job → Prop
  | u, [] => u=0
  | u, j::todo => Live j ∧ 3*base w ≤ u ∧ u+5 ≤ 3*base w+2^(w-4) ∧
      (m (u+1)).toNat=j.1 ∧ (m (u+2)).toNat=j.2.1 ∧ (m (u+3)).toNat=j.2.2.length ∧
      128 ≤ (m (u+4)).toNat ∧ chain m (m u).toNat todo
def Queue {w : ℕ} (x : Config w) (todo : List Job) := chain x.mem (x.mem 29).toNat todo
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end

-- Pop
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open DynBrooks (Config)
open Native
open Dispatch (Heap)
open StaticErrataOracleIndex.Build (base Cost Span At)
variable {w b exit : ℕ} {P : OracleProgram} {x y : Config w}
  {j : Job} {todo : List Job}
def Opened (x : Config w) (j : Job) (todo : List Job) :=
  Queue x (j::todo) ∧ x.mem 28 = x.mem (x.mem 29).toNat
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end

-- Scheduler
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open DynBrooks (Config)
open Dispatch (Heap Key)
open StaticErrataOracleIndex.Build (base Cost At)
variable {w b unit : ℕ} {C : Corpus} {P : OracleProgram} {x y : Config w}
  {edit : Bool} {body : OracleProgram}
def endPC (b : ℕ) (body : OracleProgram) := b+3+body.length+1
abbrev State (w : ℕ) := List Key → List Job → Heap w → Prop
structure Local (P : OracleProgram) (C : Corpus) (edit : Bool) (b unit : ℕ)
    (body : OracleProgram) (I : State w) : Prop where
  keep : ∀ {prefix' todo} {m z : Heap w}, I prefix' todo m →
    (∀ i, i≠28 → z i=m i) → I prefix' todo z
  visit : StaticErrataOracleIndex.Build.At P (b+3) body → ∀ (prev : List Key) (j : Job) (todo : List Job) (x : Config w),
    x.pc=b+3 → Opened x j todo → I prev (j::todo) x.mem →
    ∃ y, Cost P C x y (unit*j.2.2.length) ∧ y.pc=b+3+body.length ∧
      Queue y (expand edit j ++ todo) ∧ I (prev++[j.2]) (expand edit j ++ todo) y.mem
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end

-- QueueStart
section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Fast (depth)
open Assembly.Schedule (Queue root)
variable {w N a k b : ℕ} {C : Corpus} {P : OracleProgram} {x : Config w}
  {db : Dictionary} {edit : Bool}
structure Queued (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) (x y : Config w) : Prop where
  num : (y.mem 40).toNat=N
  budget : (y.mem 41).toNat=k
  mode : (y.mem 42).toNat=if edit then 1 else 0
  unit : (y.mem 44).toNat=1
  zero : (y.mem 45).toNat=0
  count : (y.mem 51).toNat=db.length
  here : (y.mem 29).toNat=3*base w
  free : (y.mem 61).toNat=3*base w+5
  vector : (y.mem 64).toNat=metadata w db.length
  cell : (y.mem (3*base w+4)).toNat=metadata w db.length
  queue : Queue y [root (k,entries C db)]
  keep : ∀ i,128 ≤ i → (i<3*base w ∨ 3*base w+5≤ i) → y.mem i=x.mem i
end DynApproxIdx.Main.StaticErrataOracleIndex.Build
end

-- SchedulerLink
section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
open DynBrooks (Config)
open Dispatch Fast
open StaticErrataOracleIndex.Build (base Cost Staged Queued)
variable {w N a k b d f : ℕ} {C : Corpus} {db : Dictionary} {edit : Bool} {P : OracleProgram}
  {x : Config w} {body close : OracleProgram}
structure PerNode (body close : OracleProgram) (P : OracleProgram)
    (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary)
    (b f : ℕ) (x : Config w) (I : State w) : Prop where
  seed : ∀ y : Config w, Queued N k edit C db x y → I [] [root (k,entries C db)] y.mem
  node : Local P C edit 71 (b*(depth N)^f) body I
  finish : StaticErrataOracleIndex.Build.At P (endPC 71 body) close →
    ∀ y : Config w, y.pc=endPC 71 body → Queue y [] →
    I (graph edit k (entries C db)) [] y.mem →
    ∃ z, Cost P C y z (b*quota N k edit C db*(depth N)^f) ∧
      z.pc=endPC 71 body+close.length ∧ RawImage N k edit C db z
def Parts (body close : OracleProgram) (d b f : ℕ) :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db → db ≠ [] →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ (P : OracleProgram) (x : Config w), Staged N k edit C db 42 x →
      ∃ I, PerNode body close P N k edit C db b f x I
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly.Schedule
end


