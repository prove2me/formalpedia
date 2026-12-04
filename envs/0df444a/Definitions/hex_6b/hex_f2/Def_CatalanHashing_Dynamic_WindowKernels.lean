-- Prove2me | Definitions.hex_6b.hex_f2.Def_CatalanHashing_Dynamic_WindowKernels
-- name    : CatalanHashing_Dynamic_WindowKernels
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T13:59:12.225923+00:00
-- url     : https://prove2.me/theorems/6bf2c7d4-89d9-5163-9080-5ee18a7017ec
-- title:
--   Concurrent graveyard search rounds and whole-image rebuilds
-- statement:
--   A query starts at the hash home and inspects consecutive rounds of the interleaved table. Each round exposes $H$ static cells and the next cell in each of four auxiliary lanes. The insertion and static searches may report a value, report absence, or request more cells. The deletion search may certify a static miss if the collision bit is clear. An insertion hit returns immediately. After an insertion miss, either a certified deletion match or a completed static search settles the query. The first decisive prefix determines the answer and footprint. A separate program can perform maintenance after the lookup, including reinflation.
--
--   An ordinary operation may read, write, perform a first-match descriptor probe, or adaptively evaluate measurable discrete statistics of finite batches of hash values. A boundary update can compute a new image from the old one and its bounded globals. The reference execution selects boundaries from the absolute update volume. A query cost witness bounds the first decisive round and the accesses of its maintenance phase. The prefix geometry lemma gives an $Hr$-cell static cover and an $r$-group auxiliary cover after $r$ rounds.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §§8.1–8.2, especially Lemma 8.3; round-based formulation for the mission's cell model. https://arxiv.org/html/2611.05235v1#S8.SS2

import Definitions.hex_40.hex_0d.Def_CatalanHashing_Dynamic_WindowRouting

open MeasureTheory

namespace CatalanHashing.Dynamic.WindowKernels

/-- One finite batch of hash requests and its discrete statistic. Keeping the
whole batch permits exact comparisons of oracle values before branching. -/
structure Observation (w : ℕ) where
  requests : List (ℕ × Key w)
  statistic : List unitInterval → ℕ
  measurable_statistic : Measurable (fun ω : Omega w => statistic (requests.map ω))

def Observation.eval {w : ℕ} (s : Observation w) (ω : Omega w) : ℕ :=
  s.statistic (s.requests.map ω)

/-- Adaptive finite observations with a pure return value. -/
inductive Draw (w : ℕ) (α : Type) where
  | pure (x : α)
  | sample (s : Observation w) (next : ℕ → Draw w α)

def Draw.eval {w : ℕ} {α : Type} (ω : Omega w) : Draw w α → α
  | .pure x => x
  | .sample s k => (k (s.eval ω)).eval ω

/-- The fourth auxiliary lane, inspected cyclically from the queried static home.
A full pass is sufficient even for malformed table images. -/
def deletionSlots (G S t : ℕ) (hm : 0 < BufferedRows.slots G S) :
    List (Fin (BufferedRows.slots G S)) :=
  (List.range G).map fun d =>
    ⟨BufferedRows.sidePos S (t/S+d) 3 % BufferedRows.slots G S, Nat.mod_lt _ hm⟩

/-- Pure specification for a first-match probe. The footprint includes the
stopping cell. If all tests fail, it includes every cell in the list. -/
def prefixRead {M w b : ℕ} (mem : Memory M w b) (stop : Cell w b → Bool) :
    List (Fin M) → Option (Fin M × Cell w b) × Finset (Fin M)
  | [] => (none,∅)
  | i::is => if stop (mem i) then (some (i,mem i),{i}) else
    let p := prefixRead mem stop is
    (p.1,insert i p.2)

def Draw.bind {w : ℕ} {α β : Type} (k : α → Draw w β) : Draw w α → Draw w β
  | .pure x => k x
  | .sample s next => .sample s fun n => (next n).bind k

/-- The outside option means the component is still searching. The inside
option is a completed dictionary answer, including a certified absence. -/
structure Evidence (w : ℕ) where
  inserted : Option (Answer w)
  resident : Option (Answer w)
  clear : Bool
  descriptorHit : Bool

def Evidence.decision {w : ℕ} (e : Evidence w) : Option (Answer w) :=
  match e.inserted with
  | none => none
  | some (some v) => some (some v)
  | some none => if e.clear && e.descriptorHit then some none else e.resident

/-- Inspect successively longer prefixes from the same home. An inconclusive
last round falls back to absence. Correctness requires that the resulting answer
be right on every valid trace, including resident fingerprint collisions. -/
def firstDecision {M w b : ℕ}
    (inspect : List (Cell w b) → Draw w (Evidence w)) (m : Memory M w b) :
    List (List (Fin M)) → List (Cell w b) →
      Draw w (List (Cell w b) × Answer w × ℕ)
  | [], seen => .pure (seen,none,0)
  | is::rest, seen =>
    let now := seen ++ is.map m
    (inspect now).bind fun e =>
      match e.decision with
      | some a => .pure (now,a,1)
      | none => (firstDecision inspect m rest now).bind fun (cells,a,n) =>
        .pure (cells,a,n+1)

/-- Ordinary accesses may read and write, including during a query. -/
inductive Access (M w b : ℕ) where
  | read (i : Fin M) (next : Cell w b → Access M w b)
  | write (i : Fin M) (c : Cell w b) (next : Access M w b)
  | sample (s : Observation w) (next : ℕ → Access M w b)
  | probe (addresses : List (Fin M)) (stop : Cell w b → Bool)
      (next : Option (Fin M × Cell w b) → Access M w b)
  | race (rounds : List (List (Fin M))) (inspect : List (Cell w b) → Draw w (Evidence w))
      (finish : List (Cell w b) → Answer w → Access M w b)
  | halt (a : Answer w) (g : GlobalState w)

def Access.eval {M w b : ℕ} (B : ℕ) (ω : Omega w) :
    Access M w b → Memory M w b → Outcome M w b
  | .read i next, mem =>
    let o := (next (mem i)).eval B ω mem
    {o with touched := insert i o.touched}
  | .write i c next, mem =>
    let o := next.eval B ω (Function.update mem i c)
    {o with touched := insert i o.touched}
  | .sample s next, mem => (next (s.eval ω)).eval B ω mem
  | .probe is stop next, mem =>
    let p := prefixRead mem stop is
    let o := (next p.1).eval B ω mem
    {o with touched := p.2 ∪ o.touched}
  | .race rounds inspect finish, mem =>
    let p := (firstDecision inspect mem rounds []).eval ω
    let o := (finish p.1 p.2.1).eval B ω mem
    {o with ans := p.2.1, touched := ((rounds.take p.2.2).flatten).toFinset ∪ o.touched}
  | .halt a g, mem => ⟨a,mem,g.take B,∅⟩

/-- Look up a deleted descriptor by linear probing. Empty cells and exact
matches stop the search. The continuation can distinguish these cases and
also receives the address, allowing it to write a new record at an empty cell. -/
def descriptorProbe {G S w b : ℕ} (hm : 0 < BufferedRows.slots G S) (t : ℕ)
    (decode : Cell w b → Option (ℕ × ℕ)) (wanted : ℕ × ℕ)
    (next : Option (Fin (BufferedRows.slots G S) × Cell w b) →
      Access (BufferedRows.slots G S) w b) : Access (BufferedRows.slots G S) w b :=
  .probe (deletionSlots G S t hm) (fun c =>
    match decode c with
    | none => true
    | some label => decide (label = wanted)) next

/-- A boundary update can reconstruct an entire new image using transient
memory and adaptive hash requests. Between boundaries only the ordinary
access program has access to cells. -/
structure Kernels (M w b : ℕ) where
  ordinary : Op w → GlobalState w → Access M w b
  rebuild : Op w → Memory M w b → GlobalState w →
    Draw w (Memory M w b × GlobalState w)

/-- The query reads H consecutive static addresses and one cell of each
auxiliary lane per round. Both scans start at the query's shared home. -/
def roundAddresses (G S H t j : ℕ) (hm : 0 < BufferedRows.slots G S) :
    List (Fin (BufferedRows.slots G S)) :=
  let addr (z : ℕ) : Fin (BufferedRows.slots G S) := ⟨z % _,Nat.mod_lt _ hm⟩
  ((List.range H).map fun d => addr (BufferedRows.mainPos S (t+j*H+d))) ++
    ((List.finRange 4).map fun c => addr (BufferedRows.sidePos S (t/S+j) c))

/-- After r completed rounds the scanner's entire read footprint is covered by
Hr static cells and r auxiliary groups, even when the addresses wrap. -/
theorem round_prefix_covered (G S H t limit r : ℕ) (hm : 0 < BufferedRows.slots G S) :
    BufferedRows.Covered G S t (r*H) r
      ((((List.range limit).map fun j => roundAddresses G S H t j hm).take r).flatten.toFinset) := by
  intro x hx
  simp only [List.mem_toFinset,List.mem_flatten] at hx
  obtain ⟨row,hr,hx⟩ := hx
  rw [← List.map_take] at hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  have hjr : j < r := by
    rw [List.take_range] at hj
    exact (List.mem_range.mp hj).trans_le (by omega)
  simp only [roundAddresses,List.mem_append,List.mem_map,List.mem_range] at hx
  rcases hx with ⟨d,hd,rfl⟩ | ⟨c,_,rfl⟩
  · left
    refine ⟨j*H+d,?_,by simp [Nat.add_assoc]⟩
    have up := Nat.mul_le_mul_right H hjr
    rw [Nat.succ_mul] at up
    omega
  · exact Or.inr ⟨j,hjr,c,rfl⟩

noncomputable def homeObservation {w : ℕ} (m : ℕ) (k : Key w) : Observation w where
  requests := [(0,k)]
  statistic := fun xs => min (m-1) (WindowRouting.bin m (xs.head?.getD 0))
  measurable_statistic := by
    simp only [List.map_cons,List.map_nil,List.head?_cons,Option.getD_some]
    unfold WindowRouting.bin
    fun_prop

/-- Supply evidence from each inspected prefix, the maintenance required
after a query (including reinflation), ordinary updates, and a rebuilt image. -/
structure Tables (G S w b : ℕ) where
  inspect : Key w → GlobalState w → ℕ → List (Cell w b) → Draw w (Evidence w)
  finish : Key w → GlobalState w → ℕ → List (Cell w b) → Answer w → Access (BufferedRows.slots G S) w b
  update : Op w → GlobalState w → Access (BufferedRows.slots G S) w b
  rebuild : Op w → Memory (BufferedRows.slots G S) w b → GlobalState w →
    Draw w (Memory (BufferedRows.slots G S) w b × GlobalState w)

noncomputable def Tables.kernels {G S w b : ℕ} (P : Tables G S w b) (H : ℕ)
    (hm : 0 < BufferedRows.slots G S) : Kernels (BufferedRows.slots G S) w b where
  ordinary op g :=
    match op with
    | .query k => .sample (homeObservation (G*S) k) fun t =>
      .race ((List.range (G*S)).map fun j => roundAddresses G S H t j hm)
        (P.inspect k g t) (P.finish k g t)
    | op => P.update op g
  rebuild := P.rebuild

def step {M w b : ℕ} (K : Kernels M w b) (T B volume : ℕ) (ω : Omega w)
    (op : Op w) (mem : Memory M w b) (g : GlobalState w) : Outcome M w b :=
  if volume / T = (volume + op.rebuildWords) / T then (K.ordinary op g).eval B ω mem else
    let p := (K.rebuild op mem g).eval ω
    ⟨none,p.1,p.2.take B,Finset.univ⟩

def trace {M w b : ℕ} (K : Kernels M w b) (T B : ℕ) (ω : Omega w) :
    ℕ → Memory M w b → GlobalState w → List (Op w) → List (Answer w × Finset (Fin M))
  | _, _, _, [] => []
  | v, mem, g, op::ops =>
    let o := step K T B v ω op mem g
    (o.ans,o.touched) :: trace K T B ω (v+op.rebuildWords) o.mem o.glob ops

def record {M w b : ℕ} (K : Kernels M w b) (T B : ℕ) (σ : List (Op w))
    (ω : Omega w) (i : Fin σ.length) :=
  (trace K T B ω 0 (initialMemory M w b) [] σ)[i.val]?

def footprint {M w b : ℕ} (K : Kernels M w b) (T B : ℕ) (σ : List (Op w))
    (ω : Omega w) (i : Fin σ.length) :=
  ((record K T B σ ω i).map Prod.snd).getD ∅

/-- Absolute charged volume, memory, and kernel globals just before an index.
The full prefix volume appears only in the reference execution. -/
def before {M w b : ℕ} (K : Kernels M w b) (T B : ℕ) (ω : Omega w) :
    ℕ → Memory M w b → GlobalState w → List (Op w) → ℕ →
      ℕ × Memory M w b × GlobalState w
  | v,m,g,[],_ => (v,m,g)
  | v,m,g,_::_,0 => (v,m,g)
  | v,m,g,op::ops,i+1 =>
    let o := step K T B v ω op m g
    before K T B ω (v+op.rebuildWords) o.mem o.glob ops i

/-- A query budget only needs to bound the first decisive round and the
maintenance accesses after it. A nonquery pays for its update footprint. -/
noncomputable def stepBudget {G S w b : ℕ} (P : Tables G S w b) (H : ℕ)
    (hm : 0 < BufferedRows.slots G S) (T B v : ℕ) (ω : Omega w) (op : Op w)
    (m : Memory (BufferedRows.slots G S) w b) (g : GlobalState w) (a u : ℕ) : Prop :=
  match op with
  | .query k =>
    let t := WindowRouting.home (G*S) ω k
    let rounds := (List.range (G*S)).map fun j => roundAddresses G S H t j hm
    let p := (firstDecision (P.inspect k g t) m rounds []).eval ω
    p.2.2*H ≤ a ∧ p.2.2 ≤ u ∧ BufferedRows.Covered G S t a u
      (((P.finish k g t p.1 p.2.1).eval B ω m).touched)
  | op => ∃ t < G*S, BufferedRows.Covered G S t a u
      (step (P.kernels H hm) T B v ω op m g).touched

noncomputable def budgetAt {G S w b : ℕ} (P : Tables G S w b) (H : ℕ)
    (hm : 0 < BufferedRows.slots G S) (T B : ℕ) (σ : List (Op w))
    (ω : Omega w) (i : Fin σ.length) (a u : ℕ) : Prop :=
  let s := before (P.kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i.val
  stepBudget P H hm T B s.1 ω σ[i] s.2.1 s.2.2 a u

/-- Each completed component reports its own table's answer. A clear
descriptor match certifies that the flagged static lookup is negative. -/
def Evidence.agrees {w : ℕ} (e : Evidence w) (ins resident : Answer w) : Prop :=
  (∀ a, e.inserted = some a → a = ins) ∧
  (∀ a, e.resident = some a → a = resident) ∧
  ((e.clear && e.descriptorHit) = true → resident = none)

/-- The prefix snapshots at which individual search components are consulted.
Some snapshots may repeat when cyclic addresses wrap. -/
def prefixes {M w b : ℕ} (m : Memory M w b) :
    List (List (Fin M)) → List (Cell w b) → List (List (Cell w b))
  | [], _ => []
  | is::rest, seen =>
    let now := seen ++ is.map m
    now :: prefixes m rest now

noncomputable def certificatesAt {G S w b : ℕ} (P : Tables G S w b) (H : ℕ)
    (hm : 0 < BufferedRows.slots G S) (T B : ℕ) (σ : List (Op w))
    (ω : Omega w) (i : Fin σ.length) (k : Key w) : Prop :=
  let s := before (P.kernels H hm) T B ω 0 (initialMemory _ _ _) [] σ i.val
  let t := WindowRouting.home (G*S) ω k
  let rounds := (List.range (G*S)).map fun j => roundAddresses G S H t j hm
  let snaps := prefixes s.2.1 rounds []
  let r := WindowRouting.stateAt T σ i
  let ins := r.inserted k
  let old := if k ∈ r.deleted then none else r.base.lookup k
  let e := fun cells => (P.inspect k s.2.2 t cells).eval ω
  (∀ cells ∈ snaps, (e cells).agrees ins old) ∧
    (ins.or old = none ∨ ∃ cells ∈ snaps, (e cells).decision.isSome)

end CatalanHashing.Dynamic.WindowKernels


