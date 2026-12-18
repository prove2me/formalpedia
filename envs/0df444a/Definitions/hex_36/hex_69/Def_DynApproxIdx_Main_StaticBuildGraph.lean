-- Prove2me | Definitions.hex_36.hex_69.Def_DynApproxIdx_Main_StaticBuildGraph
-- name    : DynApproxIdx_Main_StaticBuildGraph
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T11:52:20.16031+00:00
-- url     : https://prove2.me/theorems/3669d02b-ccc4-5232-a306-36b63660ab2d
-- title:
--   Physical construction contract for the static errata graph
-- statement:
--   Construct a fixed oracle-machine program fragment for both distance measures and every admissible error budget. Starting with the staged dictionary at instruction 40, write the recursive index in high memory, with a root pointer, terminal row references, and the first free address. The static records must include the sorted leaves, reference descriptors, rank trees and child links needed by the traversal. The code must work inside any containing program with that fragment in place. It must finish at the first instruction past the fragment within a fixed polynomial in the binary depth per unit of the explicit storage quota. The quota counts the input, terminal labels and recursive catalogue. Initialization, scratch allocation, label publication and repeated queries are handled by the parent reduction.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_77.hex_f9.Def_DynApproxIdx_Main_StaticRankDescent
import Definitions.hex_dc.hex_63.Def_DynApproxIdx_Main_StaticFastLayout
import Definitions.hex_4d.hex_0b.Def_DynApproxIdx_Main_StaticDescriptorSearch
set_option autoImplicit false

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config)
open ErrataCosts ErrataDivergence DescLCE

abbrev Mem := ℕ → ℕ

def regs {w : ℕ} (x : Config w) : Mem := fun i => (x.mem i).toNat
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config)
open ErrataCosts ErrataDivergence DescLCE

def tag : Seg → ℕ | .span .. => 1 | .lit _ => 2

def payload : Seg → ℕ | .span h _ _ => h | .lit a => a

def off : Seg → ℕ | .span _ o _ => o | .lit _ => 0

def Small (w : ℕ) (C : Corpus) : Prop := 4 ≤ w ∧
  ∀ i, (wordAt C i).length < 2^(w-1) ∧ ∀ a ∈ wordAt C i, a < 2^(w-1)

def Good (w : ℕ) (C : Corpus) (s : Seg) :=
  s.Valid (wordAt C) ∧ payload s < 2^(w-1)

def Tape (w : ℕ) (C : Corpus) (m : Mem) (p : ℕ) : Desc → Prop
 | [] => 128 ≤ p ∧ p < 2^(w-1) ∧ m p = 0
 | s::ss => 128 ≤ p ∧ m p = tag s ∧ m (p+1) = payload s ∧ m (p+2) = off s ∧
    m (p+3) = s.n ∧ Good w C s ∧ Tape w C m (p+4) ss
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config)
open ErrataCosts ErrataDivergence DescLCE

abbrev spell (C : Corpus) (D : Desc) := Desc.word (wordAt C) D
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config)
open ErrataCosts ErrataDivergence DescLCE

/-- Metadata at header p contains the number of rows and an array of
descriptor pointers. Row identifiers belong to the parallel terminal table. -/
abbrev Rows := List (ℕ × Desc)

def Vector (w : ℕ) (C : Corpus) (m : Mem) (p : ℕ) (T : Rows) :=
  128 ≤ p ∧ p + T.length < 2^(w-1) ∧ m p = T.length ∧
  ∀ i < T.length, Tape w C m (m (p+i+1)) (rowDesc T i)
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Leaf
open DynBrooks (Config)
open ErrataCosts ErrataDivergence DescLCE

def Short (T : Rows) (h : ℕ) := ∀ i < T.length, (rowDesc T i).length ≤ h
end DynApproxIdx.Main.StaticErrataOracleIndex.Leaf

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native Leaf ErrataCosts
variable {w : ℕ}

def At (P : OracleProgram) (b : ℕ) (code : OracleProgram) :=
  ∀ i, (h : i<code.length) → P[b+i]? = some code[i]

structure Span (P : OracleProgram) (c : Corpus) (x y : Config w) (n : ℕ) : Prop where
  ev : run P c x n=y
  safe : Silent P c x n
  out : y.output=x.output
end DynApproxIdx.Main.StaticErrataOracleIndex.Build

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native Leaf ErrataCosts

def base (w : ℕ) := 2^(w-2)
end DynApproxIdx.Main.StaticErrataOracleIndex.Build

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native Leaf ErrataCosts

def raw (c : Corpus) (h : ℕ) : Desc := [.span h 0 (wordAt c h).length]
end DynApproxIdx.Main.StaticErrataOracleIndex.Build

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native Leaf ErrataCosts
variable {w : ℕ}

def metadata (w n : ℕ) := base w+6*n

structure Staged (N k : ℕ) (edit : Bool) (c : Corpus) (db : Dictionary) (exit : ℕ) (x : Config w) : Prop where
  pc : x.pc=exit
  inp : x.input=[]
  out : x.output=[]
  Nval : (x.mem 40).toNat=N
  kval : (x.mem 41).toNat=k
  mode : (x.mem 42).toNat=if edit then 1 else 0
  unit : (x.mem 44).toNat=1
  zero : (x.mem 45).toNat=0
  stop : (x.mem 46).toNat=metadata w db.length+1+db.length
  count : (x.mem 51).toNat=db.length
  room : metadata w db.length+1+db.length<2^(w-1)
  small : Small w c
  size : (x.mem (metadata w db.length)).toNat=db.length
  vector : ∀ i,i<db.length → (x.mem (metadata w db.length+1+i)).toNat=base w+1+6*i
  row : ∀ i,(hi : i<db.length) → (x.mem (base w+6*i)).toNat=db[i].1 ∧
    Tape w c (regs x) (base w+6*i+1) (raw c db[i].2)
  blank : ∀ j,128≤j → (j<base w ∨ metadata w db.length+1+db.length≤j) → x.mem j=0
end DynApproxIdx.Main.StaticErrataOracleIndex.Build

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Build
open DynBrooks (Config)
open Native Leaf ErrataCosts
variable {w : ℕ}

structure Cost (P : OracleProgram) (c : Corpus) (x y : Config w) (l : ℕ) : Prop where
  ev : ∃ t ≤ l,Span P c x y t
  inp : y.input=x.input
end DynApproxIdx.Main.StaticErrataOracleIndex.Build

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles DescLCE
variable {w : ℕ}

/-- Each prepared record encodes just one pattern operation and a reference
to a child dictionary. No part of the input pattern is stored in the index.
0=identity, 1=drop d, 2=drop (d+1), 3=delete, 4=insert, 5=replace. -/
structure Ticket where
  k : ℕ
  rows : List Entry
  op : ℕ

def prior (edit : Bool) (k : ℕ) (db : List Entry) (g : Route) :=
  g.lower.map fun z => Ticket.mk k (expand edit (ref db) (pieceRows (groups db) z)) 0

def later (edit : Bool) (k : ℕ) (db : List Entry) (g : Route) :=
  g.upper.flatMap fun z =>
    let ys := pieceRows (groups db) z
    if edit then [Ticket.mk k ys 3,⟨k,ys,4⟩,⟨k,ys,5⟩] else [Ticket.mk k ys 5]

def tieRows (bs : List Bucket) (g : Route) : List Entry :=
  match g.equal with
  | none => []
  | some i => dropRows i.1 (contentsOf bs i.1)

def innerSide (edit : Bool) (k : ℕ) (bs : List Bucket) (zs : List Piece) :=
  zs.flatMap fun z =>
    let ys := pieceRows bs z
    if edit then [Ticket.mk k ys 2,⟨k,peel ys,1⟩,⟨k,peel ys,2⟩] else [Ticket.mk k (peel ys) 2]

def innerTickets (edit : Bool) (k : ℕ) (bs : List Bucket) (g : Route) :=
  innerSide edit k bs g.lower ++ innerSide edit k bs g.upper ++ [⟨k+1,peel (middle bs g),2⟩]

/-- One of three static lists per outer lookup, followed by at most
one static list from the inner lookup. -/
def outerMenu (edit : Bool) (k : ℕ) (db : List Entry) (g : Route) (endP endR : Bool) :=
  prior edit k db g ++
  if endP then [Ticket.mk (k+1) [] 1]
  else if endR then []
  else later edit k db g ++ [Ticket.mk (k+1) (tieRows (groups db) g) 1]

abbrev AddressBook := Route → ℕ × ℕ

def lesser (i : Item) (c : Tree) (g : Route) : Route :=
  ⟨g.lower,g.equal,g.upper++[.one i,.sub c],g.steps+1⟩

def greater (a : Tree) (i : Item) (g : Route) : Route :=
  ⟨[.sub a,.one i]++g.lower,g.equal,g.upper,g.steps+1⟩

/-- The five-word rank interpreter also reads a second tree of pointers.
Its middle fields carry payloads for all equality hits and strict gaps. -/
def routeTape (w p : ℕ) (f : AddressBook) : Tree → List ℕ
  | .empty =>
    let t := f ⟨[],none,[],0⟩
    [2^(w-1),t.1,t.2,0,0]
  | .node a i c =>
    let t := f ⟨[.sub a],some i,[.sub c],1⟩
    [i.1,t.1,t.2,p+5,p+5+slots (annotate a)] ++
      routeTape w (p+5) (f ∘ lesser i c) a ++
      routeTape w (p+5+slots (annotate a)) (f ∘ greater a i) c

/-- Non-pattern data stored by the builder, as a dictionary pointer and
absolute rank offset. The operation code is one of the six pattern edits. -/
abbrev Link := Ticket → ℕ × ℕ

def triplet (f : Link) (t : Ticket) : List ℕ := [t.op,(f t).1,(f t).2]

def Records (f : Link) (xs : List Ticket) (m : ℕ → BitVec w) (addr : ℕ) :=
  128 ≤ addr ∧ addr + 3*xs.length ≤ 2^w ∧ Tape m addr (xs.flatMap (triplet f))

/-- Allocations of child metadata and of the vector belonging to each route. -/
abbrev Directory := Route → List Ticket

def Router (w p : ℕ) (m : ℕ → BitVec w) (tree : Tree)
    (f : Link) (pos : Route → ℕ) (dir : Directory) :=
  128 ≤ p ∧ p+slots (annotate tree) ≤ 2^w ∧ SmallKeys w (annotate tree) ∧
    Tape m p (routeTape w p (fun g => (pos g,(dir g).length)) tree) ∧
    ∀ q, Records f (dir (route q tree)) m (pos (route q tree))
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles DescLCE

/-- For the terminal route the outer query is the *fixed* reference length.
Storing this common prefix on each inner hit/gap removes a second traversal.
It duplicates O(log n) pointers per inner record and no dictionary leaves. -/
def innerDirectory (edit : Bool) (k : ℕ) (db : List Entry) (g : Route) :=
  prior edit k db (ErrataBuckets.splitAt (groups db) (ref db).length) ++
    innerTickets edit k (bins NextLetter.tag (terminalRows db)) g

def directory (edit : Bool) (k : ℕ) (db : List Entry) (mode : ℕ) : Directory :=
  if mode = 4 then innerDirectory edit k db
  else fun g => outerMenu edit k db g (decide (mode = 2)) false

def routeBuckets (db : List Entry) (selector : ℕ) :=
  if selector = 4 then bins NextLetter.tag (terminalRows db) else groups db

def selectTree (db : List Entry) (selector : ℕ) := treeOf (weights (routeBuckets db selector))
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles DescLCE
variable {w : ℕ}

abbrev Heap (w : ℕ) := ℕ → BitVec w

def heapRegs (m : Heap w) : Leaf.Mem := fun i => (m i).toNat
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles DescLCE
variable {w : ℕ}

/-- The entire static map is independent of incoming queries. Each key
identifies a dictionary, its table pointer and its absolute label offset. -/
structure Arena (w : ℕ) where
  C : Corpus
  edit : Bool
  tabs : Tables
  base : ℕ
  limit : ℕ
  K : ℕ
  cells : Heap w
  present : ℕ → List Entry → ℕ → ℕ → Prop

def flatRecord (A : Arena w) (m : Heap w) (db : List Entry) (addr offset : ℕ) :=
  (m (addr-1)).toNat = 0 ∧ (db ≠ [] → zeroLabD db ∈ A.tabs) ∧
  offset = locate (zeroLabD db) A.tabs ∧
  ∃ T, Leaf.Vector w A.C (heapRegs m) addr T ∧ rowsOf (wordAt A.C) T = sortRows db ∧
       Leaf.Short T (2*A.K+1)

def materialized (edit : Bool) (k : ℕ) (db : List Entry) (τ : Ticket) :=
  ∃ mode q : ℕ, (mode = 2 ∨ mode = 3 ∨ mode = 4) ∧
    (mode = 3 → q < (ref db).length) ∧ (mode = 4 → 0 < q) ∧
    τ ∈ directory edit k db mode (route q (selectTree db mode))

def innerRecord (A : Arena w) (m : Heap w) (k : ℕ) (db : List Entry) (addr offset : ℕ) :=
  addr+6 < A.base ∧ (m (addr+6)).toNat = A.limit ∧
  (m (addr+5)).toNat = (ref db).length ∧ (ref db).length+1 < 2^(w-1) ∧
  (m addr).toNat = db.length ∧
  (∀ a ∈ ref db, a+1 < 2^(w-1)) ∧
  offset = locate (terminal (groups db)) A.tabs ∧ offset+db.length < 2^(w-1) ∧
  (∃ ptr, (m (addr+1)).toNat = ptr ∧ 128 ≤ ptr ∧ ptr+(10*db.length+5) ≤ 2^w ∧
    Tape m ptr (tapeOf w ptr offset (weights (groups db)))) ∧
  (∃ E, Leaf.Tape w A.C (heapRegs m) (m (addr-1)).toNat E ∧
    (m (addr-1)).toNat + 4*E.length < A.base ∧ Leaf.spell A.C E = ref db ∧ E.length ≤ 2*A.K+1) ∧
  ∃ f : Link, (∀ u, u=2 ∨ u=3 ∨ u=4 → ∃ pos,
    Router w (m (addr+u)).toNat m (selectTree db u) f pos (directory A.edit k db u)) ∧
    ∀ τ, materialized A.edit k db τ → A.present τ.k τ.rows (f τ).1 (f τ).2
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles DescLCE

/-- Every nonempty dictionary carries its budget and its actual rows.
This list keeps repeated occurrences, with exactly the same multiplicities
and order as the already verified Fast.tables catalogue. -/
abbrev Key := ℕ × List Entry

abbrev Nodes := List Key

abbrev Indexer := List Entry → Nodes

def enumerateTree (pack : Piece → Nodes) (leaf : Item → Nodes) : Tree → Nodes
  | .empty => pack (.sub .empty)
  | .node a x b =>
    pack (.sub (.node a x b)) ++ pack (.one x) ++ leaf x ++
      enumerateTree pack leaf a ++ enumerateTree pack leaf b

def ipack (prev : Indexer) (rows : List Entry) (z : Piece) : Nodes :=
  let ys := pieceRows (bins tag rows) z
  prev ys ++ prev (peel ys)

def ileaf (next : Indexer) (rows : List Entry) (i : Item) : Nodes :=
  if i.1 = 0 then [] else next (peel (contentsOf (bins tag rows) i.1))

def iplan (prev next : Indexer) (rows : List Entry) : Nodes :=
  enumerateTree (ipack prev rows) (ileaf next rows) (routeTree (bins tag rows))

def opack (edit : Bool) (prev : Indexer) (db : List Entry) (z : Piece) : Nodes :=
  let ys := pieceRows (groups db) z
  prev (expand edit (ref db) ys) ++ prev ys

def oleaf (prev next : Indexer) (db : List Entry) (i : Item) : Nodes :=
  let ys := dropRows i.1 (contentsOf (groups db) i.1)
  if i.1 = (ref db).length then iplan prev next ys else next ys

def oplan (edit : Bool) (prev next : Indexer) (db : List Entry) : Nodes :=
  enumerateTree (opack edit prev db) (oleaf prev next db) (routeTree (groups db))

def walkNodes (edit : Bool) (k : ℕ) (prev : Indexer) : ℕ → Indexer
  | 0,_ => []
  | fuel+1,db => if db = [] then [] else
    (k+1,db) :: oplan edit prev (walkNodes edit k prev fuel) db

def graph (edit : Bool) : ℕ → Indexer
  | 0,db => if db = [] then [] else [(0,db)]
  | k+1,db => walkNodes edit k (graph edit k) (depth db.length) db
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles DescLCE

def vectorStride (n : ℕ) := 3*(8*depth n+1)

def routerSpace (n : ℕ) := 10*n+5+(2*n+1)*vectorStride n

/-- The shared empty record is charged once in catalogueSpace. -/
def nodeSpace (K j n : ℕ) :=
  if n = 0 then 0 else if j = 0 then 2+n*(8*K+6)
  else 8+(8*K+5)+(10*n+5)+3*routerSpace n

def catalogueSpace (K : ℕ) (xs : Nodes) :=
  2+(xs.map fun key => nodeSpace K key.1 key.2.length).sum
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch
open DynBrooks (Config)
open Native RankRAM Fast ErrataDivergence ErrataBuckets WeightedGroups NextLetter GroupRouting MajorityReference EqualDepth ErrataCosts S2 S2b StaticRank PairedStaticRectangles DescLCE

def slotSize (K : ℕ) := 8*K+13

def slotCount (base limit : ℕ) := limit-base+1

def slotEnd (K base limit : ℕ) := limit + slotCount base limit + slotSize K * slotCount base limit
end DynApproxIdx.Main.StaticErrataOracleIndex.Dispatch

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open StaticErrataOracleIndex.Build (base Staged Cost)
variable {w : ℕ}

def Reg (x : Config w) (r v : ℕ) := (x.mem r).toNat = v
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Fast
open StaticErrataOracleIndex.Build (base Staged Cost)

def limit (p N : ℕ) := p+5 + 32*(Nat.log 2 N + 1)

def imageSize (edit : Bool) (k : ℕ) (C : Corpus) (db : Dictionary) :=
  (labels edit k (entries C db)).length
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Fast Dispatch
open StaticErrataOracleIndex.Build (base Staged Cost)
variable {w : ℕ}

def volume (N : ℕ) := 4*(Nat.log 2 N+1)

abbrev Directory := ℕ → List ErrataBuckets.Entry → ℕ → ℕ → Prop

def rootArena (N k p : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary)
    (x : Config w) (dir : Directory) : Arena w :=
  ⟨C,edit,tables edit k (entries C db),p+5,limit p N,volume N,x.mem,dir⟩
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Dispatch
open StaticErrataOracleIndex.Build (base Staged Cost)
variable {w : ℕ}

def Nodes (N k p m : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) (x : Config w) :=
  ∃ dir : Directory, dir k (entries C db) m 0 ∧
    ∀ j rows addr off, dir j rows addr off →
    129 ≤ addr ∧ addr < p ∧
    ∀ (cells : Heap w), (∀ i, base w ≤ i → i < p → cells i = x.mem i) →
    let A := rootArena N k p edit C db x dir
    match j with
    | 0 => flatRecord A cells rows addr off
    | j+1 => if rows = [] then flatRecord A cells rows addr off else innerRecord A cells j rows addr off
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Fast Dispatch
open StaticErrataOracleIndex.Build (base Staged Cost)
variable {w : ℕ}

/-- All index data are in the half-open interval [base,p).
The vector includes row references, pointing one cell past the label. -/
structure Built (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary)
    (x : Config w) (s m p : ℕ) : Prop where
  num : Reg x 40 N
  one : Reg x 44 1
  zero : Reg x 45 0
  src : Reg x 53 s
  root : Reg x 58 m
  scratch : Reg x 59 p
  above : base w ≤ s
  fits : s + 1 + imageSize edit k C db ≤ p
  addr : p+5 ≤ 3*2^(w-3)
  count : Reg x s (imageSize edit k C db)
  ids : ∀ i, (hi : i < (labels edit k (entries C db)).length) →
    ∃ q, base w ≤ q ∧ q < p ∧ Reg x (s+1+i) (q+1) ∧ Reg x q (labels edit k (entries C db))[i]
  blank : ∀ j, p ≤ j → j < slotEnd (volume N) (p+5) (limit p N) → x.mem j=0
  nodes : Nodes N k p m edit C db x
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Fast Dispatch
open StaticErrataOracleIndex.Build (base Staged Cost)

def quota (N k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary) :=
  128*(db.length+1) + 4*imageSize edit k C db +
    catalogueSpace (volume N) (graph edit k (entries C db))
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly

namespace DynApproxIdx.Main.StaticErrataOracleIndex.Assembly
open DynBrooks (Config)
open Fast
open StaticErrataOracleIndex.Build (base Staged Cost)

/-- A remaining compiler body can use any fixed polynomial in depth per
allocated cell. Its input is a descriptor vector. It need only return
a graph in high memory, with label references and a root pointer. -/
def BuildGraph (core : OracleProgram) (d b f : ℕ) :=
  ∀ (N a k : ℕ) (edit : Bool) (C : Corpus) (db : Dictionary),
    2 ≤ N → k ≤ Nat.log 2 N → Valid N a C db →
    ∀ w : ℕ, d * Nat.clog 2 (N+a+3) ≤ w →
    ∀ (P : OracleProgram), StaticErrataOracleIndex.Build.At P 40 core →
    ∀ y : Config w, Staged N k edit C db 40 y →
    ∃ x : Config w, Cost P C y x (b*quota N k edit C db*(depth N)^f) ∧
      x.pc=40+core.length ∧ ∃ s m p, p ≤ base w + quota N k edit C db ∧
      (p+5 ≤ 3*2^(w-3) → Built N k edit C db x s m p)
end DynApproxIdx.Main.StaticErrataOracleIndex.Assembly


