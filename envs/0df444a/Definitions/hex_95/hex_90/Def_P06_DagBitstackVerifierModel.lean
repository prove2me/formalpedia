-- Prove2me | Definitions.hex_95.hex_90.Def_P06_DagBitstackVerifierModel
-- name    : P06_DagBitstackVerifierModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:47:02.125691+00:00
-- url     : https://prove2.me/theorems/95905dde-c91a-5ee7-bdf5-d68b76e29702
-- title:
--   A six-plane query DAG encoding and a counted bit-stack verifier
-- statement:
--   Defines topologically numbered binary query graphs, conflict blocking, raw bit words, unary counters and sequential bit scans, a finite verifier program, its ghost cost, and the correctness contract.
-- source:
--   Direct construction of a bounded-loop verifier over read-only bit words and unary counters, with explicit cost recurrences for the machine operations.

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace DAGBits
abbrev Word := List Bool
variable {n : Nat}

/-- One-hot adjacency rows in topological order. Label ids also range over Fin n.
    The three unary fields use diagonal cells; off-diagonal padding is ignored. -/
structure Graph (n : Nat) where
  root : Fin n → Prop
  poison : Fin n → Prop
  slot : Fin n → Prop
  query : Fin n → Fin n → Prop
  edge : Bool → Fin n → Fin n → Prop

def Single (p : Fin n → Prop) := ∀ i j, p i → p j → i = j

def GoodSide (G : Graph n) (b : Bool) (i : Fin n) :=
  Single (G.edge b i) ∧ (∀ j, G.edge b i j → i < j) ∧
  ((∃ j, G.edge b i j) ↔ ∃ v, G.query i v)

def Valid (G : Graph n) :=
  (∃ i, G.root i) ∧ Single G.root ∧ (∃ i, G.poison i) ∧ Single G.poison ∧
  ∀ i, Single (G.query i) ∧ (G.poison i → ¬∃ v, G.query i v) ∧
    GoodSide G false i ∧ GoodSide G true i

inductive Path (G : Graph n) : Fin n → List (Fin n × Bool) → Prop where
  | stop {i} (hp : G.poison i) : Path G i []
  | step {i j v b tr} (hq : G.query i v) (he : G.edge b i j) (tail : Path G j tr) :
      Path G i ((v,b)::tr)

def Conflict (tr : List (Fin n × Bool)) (v : Fin n) := (v,false) ∈ tr ∧ (v,true) ∈ tr

def Escapes (G : Graph n) (S : Finset (Fin n)) :=
  ∃ i tr, G.root i ∧ Path G i tr ∧ ∀ v ∈ S, ¬Conflict tr v

noncomputable def slots (G : Graph n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter G.slot

def Blocked (G : Graph n) := ∃ S : Finset (Fin n), S.card ≤ (slots G).card ∧ ¬Escapes G S

/-- A slot with zero or several names denotes no variable. Thus every word
    decodes to a legal set, even if it uses duplicate or ambiguous slots. -/
def Pick (G : Graph n) (M : Fin n → Fin n → Prop) (v : Fin n) :=
  ∃ a, G.slot a ∧ M a v ∧ ∀ w, M a w → w = v

noncomputable def picked (G : Graph n) (M : Fin n → Fin n → Prop) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (Pick G M)

/-- Active nodes certify a path by pointing along an actual stored edge to another
    active node. On the path, selected labels must agree with a single bit table. -/
def Next (G : Graph n) (S : Finset (Fin n)) (A : Fin n → Bool) (U : Fin n → Prop)
    (i : Fin n) (b : Bool) :=
  ∃ v j, G.query i v ∧ G.edge b i j ∧ U j ∧ (v ∈ S → A v = b)

def Certificate (G : Graph n) (S : Finset (Fin n))
    (U : Fin n → Prop) (A B : Fin n → Bool) :=
  (∃ i, G.root i ∧ U i) ∧ ∀ i, U i → G.poison i ∨ Next G S A U i (B i)

def Agree (S : Finset (Fin n)) (A : Fin n → Bool) (tr : List (Fin n × Bool)) :=
  ∀ v b, (v,b) ∈ tr → v ∈ S → A v = b

end DAGBits

namespace DAGBits

/- Deterministic read-only bit stacks and unary counters. A read cursor can be
   copied and the head tested or popped. No bit indexing, multiplication or
   relation lookup is a unit instruction. The Nat cost component is a ghost
   trace length, never inspected by the executing program. -/
abbrev Timed (α : Type) := α × Nat

def skip : Nat → Word → Timed Word
  | 0, w => (w,1)
  | k+1, w => let r := skip k w.tail; (r.1,r.2+1)

def rows (n : Nat) : Nat → Word → Timed Word
  | 0, w => (w,1)
  | k+1, w =>
    let a := skip n w
    let r := rows n k a.1
    (r.1,a.2+r.2+1)

/-- Form k*n+i in unary using k rounds of n pushes. -/
def push : Nat → Nat → Timed Nat
  | 0, i => (i,1)
  | n+1, i => let r := push n (i+1); (r.1,r.2+1)

def offset (n : Nat) : Nat → Nat → Timed Nat
  | 0, i => (i,1)
  | k+1, i => let a := push n i; let r := offset n k a.1; (r.1,a.2+r.2+1)

def seek (w : Word) (n k i j : Nat) : Timed Word :=
  let a := offset n k i
  let b := rows n a.1 w
  let c := skip j b.1
  (c.1,a.2+b.2+c.2+1)

def ltScan : Nat → Nat → Timed Bool
  | 0, 0 => (false,1)
  | 0, _+1 => (true,1)
  | _+1, 0 => (false,1)
  | a+1,b+1 => let r := ltScan a b; (r.1,r.2+1)

/-- All indices run down a unary stack. There is no short-circuiting in the bound. -/
def loop (f : Nat → Timed Bool) : Nat → Timed Bool
  | 0 => (true,1)
  | k+1 => let a := f k; let r := loop f k; (a.1 && r.1,a.2+r.2+2)

inductive Reg where | src | dst | varId | key | alt deriving DecidableEq
inductive Tape where | graph | marks | path
structure State where
  size : Nat
  graph : Word
  marks : Word
  path : Word

def State.tape (s : State) : Tape → Word
  | .graph => s.graph
  | .marks => s.marks
  | .path => s.path

abbrev Env := Reg → Nat
def put (e : Env) (r : Reg) (x : Nat) : Env := fun a => if a = r then x else e a

/-- Finite program syntax: bit scan, unary comparison, Boolean gates and bounded loops. -/
inductive Code where
  | bit (t : Tape) (k : Fin 6) (i j : Reg)
  | lt (i j : Reg)
  | neg (p : Code)
  | both (p q : Code)
  | all (i : Reg) (p : Code)

def run (s : State) : Code → Env → Timed Bool
  | .bit t k i j, e =>
    let a := seek (s.tape t) s.size k (e i) (e j)
    (a.1.head?.getD false,a.2+1)
  | .lt i j, e => ltScan (e i) (e j)
  | .neg p, e => let a := run s p e; (!a.1,a.2+1)
  | .both p q, e => let a := run s p e; let b := run s q e; (a.1 && b.1,a.2+b.2+1)
  | .all r p, e => loop (fun x => run s p (put e r x)) s.size

def cell (w : Word) (n k i j : Nat) := w[n*(k*n+i)+j]?.getD false

def Holds (s : State) : Code → Env → Prop
  | .bit t k i j, e => cell (s.tape t) s.size k (e i) (e j) = true
  | .lt i j, e => e i < e j
  | .neg p, e => ¬Holds s p e
  | .both p q, e => Holds s p e ∧ Holds s q e
  | .all r p, e => ∀ i : Fin s.size, Holds s p (put e r i)

def weight : Code → Nat
  | .bit .. | .lt .. => 33
  | .neg p => weight p + 1
  | .both p q => weight p + weight q + 1
  | .all _ p => weight p + 3

def depth : Code → Nat
  | .bit .. | .lt .. => 2
  | .neg p => depth p
  | .both p q => max (depth p) (depth q)
  | .all _ p => depth p + 1

end DAGBits

namespace DAGBits
open Reg Code

def State.dag (s : State) : Graph s.size where
  root i := cell s.graph s.size 0 i i = true
  poison i := cell s.graph s.size 1 i i = true
  slot i := cell s.graph s.size 2 i i = true
  query i v := cell s.graph s.size 3 i v = true
  edge b i j := cell s.graph s.size (if b then 5 else 4) i j = true

def State.label (s : State) := fun i v : Fin s.size => cell s.marks s.size 0 i v = true
def State.active (s : State) := fun i : Fin s.size => cell s.path s.size 0 i i = true
def State.assign (s : State) := fun v : Fin s.size => cell s.path s.size 1 v v
def State.branch (s : State) := fun i : Fin s.size => cell s.path s.size 2 i i

noncomputable def State.selected (s : State) := picked s.dag s.label

def either (p q : Code) := neg (both (neg p) (neg q))
def implies (p q : Code) := neg (both p (neg q))
def iffC (p q : Code) := both (implies p q) (implies q p)
def someC (r : Reg) (p : Code) := neg (all r (neg p))
def equal (r u : Reg) := both (neg (lt r u)) (neg (lt u r))

def flag (k : Fin 6) (r : Reg) := bit .graph k r r
def pin (k : Fin 6) := both (someC src (flag k src))
  (all src (all dst (implies (flag k src) (implies (flag k dst) (equal src dst)))))

def singleRow (k : Fin 6) := all dst (all varId (implies (bit .graph k src dst)
  (implies (bit .graph k src varId) (equal dst varId))))
def existsRow (k : Fin 6) := someC dst (bit .graph k src dst)
def side (k : Fin 6) := both (singleRow k) (both
  (all dst (implies (bit .graph k src dst) (lt src dst)))
  (iffC (existsRow k) (existsRow 3)))
def validCode := both (pin 0) (both (pin 1) (all src (both (singleRow 3)
  (both (implies (flag 1 src) (neg (existsRow 3))) (both (side 4) (side 5))))))

def chose := someC key (both (flag 2 key) (both (bit .marks 0 key varId)
  (all alt (implies (bit .marks 0 key alt) (equal alt varId)))))

def activeAt (r : Reg) := bit .path 0 r r

def testBit (k : Fin 6) (r : Reg) (b : Bool) :=
  if b then bit .path k r r else neg (bit .path k r r)

def advance (b : Bool) := someC varId (someC dst (both (bit .graph 3 src varId)
  (both (bit .graph (if b then 5 else 4) src dst) (both (activeAt dst)
    (implies chose (testBit 1 varId b))))))

def follow := either (both (testBit 2 src false) (advance false))
  (both (testBit 2 src true) (advance true))

def pathCode := both (someC src (both (flag 0 src) (activeAt src)))
  (all src (implies (activeAt src) (either (flag 1 src) follow)))

end DAGBits

namespace DAGBits

/-- k row-major square planes; the arithmetic below is for encoding, not the verifier. -/
def pack (n k : Nat) (f : Nat → Fin n → Fin n → Bool) : Word :=
  List.ofFn fun q : Fin (n*(k*n)) =>
    if hi : q.val / n % n < n then
      if hj : q.val % n < n then f (q.val / n / n) ⟨_,hi⟩ ⟨_,hj⟩ else false
    else false

/-- Header 1^n 0. The remaining cursor retains the delimiter so that even an
    all-ones word fails the exact end test, without reading past the tape. -/
def header : Word → Timed (Nat × Word)
  | [] => ((0,[]),1)
  | false::w => ((0,false::w),1)
  | true::w => let a := header w; ((a.1.1+1,a.1.2),a.2+2)

def size (w : Word) := (header w).1.1
def rest (w : Word) := (header w).1.2

def frame (w : Word) := w.length = size w + 1 + size w*(6*size w)

def endTest (n : Nat) (w : Word) : Timed Bool :=
  let t := seek w n 6 0 0
  (match t.1 with | [_] => true | _ => false,t.2+2)

def input (w m p : Word) : State := ⟨size w,(rest w).tail,m,p⟩

def encode (n : Nat) (f : Nat → Fin n → Fin n → Bool) :=
  List.replicate n true ++ false :: pack n 6 f

end DAGBits

namespace DAGBits

def decoded (w : Word) := (input w [] []).dag
noncomputable def labels (w m : Word) := (input w m []).selected

def legal (w : Word) := frame w ∧ Valid (decoded w)
def language (w : Word) := legal w ∧ Blocked (decoded w)

def evidence (w m p : Word) := Certificate (decoded w) (labels w m)
  (input w m p).active (input w m p).assign (input w m p).branch

/-- Reject malformed words before consulting either certificate. The result
    `some true` denotes an escaping path, `some false` an unsuccessful challenge. -/
def judge (w m p : Word) : Timed (Option Bool) :=
  let h := header w
  let t := endTest h.1.1 h.1.2
  let initial := h.2+t.2+1
  if t.1 then
    let s : State := ⟨h.1.1,h.1.2.tail,m,p⟩
    let v := run s validCode (fun _ => 0)
    if v.1 then
      let r := run s pathCode (fun _ => 0)
      (some r.1,initial+v.2+r.2+3)
    else (none,initial+v.2+2)
  else (none,initial)

end DAGBits

namespace DAGBits

variable {n : Nat}

/-- Specify the bits of every graph. Arbitrary unary predicates and row relations
    have representations; validity is checked on the resulting word, not assumed. -/
noncomputable def fields (G : Graph n) (k : Nat) (i j : Fin n) : Bool := by
  classical
  exact match k with
    | 0 => decide (G.root i)
    | 1 => decide (G.poison i)
    | 2 => decide (G.slot i)
    | 3 => decide (G.query i j)
    | 4 => decide (G.edge false i j)
    | _ => decide (G.edge true i j)

def bodyDag (n : Nat) (body : Word) := (State.mk n body [] []).dag

/-- The bit-stack machine reads unary n followed by six square bit planes. -/
def EncodingContract : Prop :=
  ∀ (d : Nat) (G : Graph d),
    let w := encode d (fields G)
    w.length = d + 1 + d*(6*d) ∧ size w = d ∧ bodyDag d (rest w).tail = G ∧
      (language w ↔ Valid G ∧ Blocked G)

/-- A valid trace starts at a root, follows query rows and ends at poison.
    The length bound also applies to traces from intermediate nodes. -/
def PathContract : Prop :=
  ∀ (d : Nat) (G : Graph d), Valid G →
    ∀ i tr, Path G i tr → i.val + tr.length < d

/-- The second output is the ghost step count of the specific machine `judge`. -/
def WordContract (w : Word) : Prop :=
  (∀ m p, (judge w m p).2 ≤ 2300*(w.length+1)^7) ∧
  (∀ m p, (judge w m p).1 = none ↔ ¬legal w) ∧
  (∀ m, (legal w ∧ Escapes (decoded w) (labels w m)) ↔
    ∃ p : Word, p.length ≤ w.length ∧ (judge w m p).1 = some true) ∧
  (language w ↔ ∃ m : Word, m.length ≤ w.length ∧ ∀ p : Word, p.length ≤ w.length →
    (judge w m p).1 = some false)

def Statement : Prop :=
  EncodingContract ∧ PathContract ∧ ∀ w : Word,
    WordContract w ∧
    (∀ m, (labels w m).card ≤ (slots (decoded w)).card) ∧
    (frame w → ∀ S : Finset (Fin (size w)), S.card ≤ (slots (decoded w)).card →
      ∃ m : Word, m.length ≤ w.length ∧ labels w m = S) ∧
    (∀ m p, (judge w m p).1 = some false ↔ legal w ∧ ¬evidence w m p)

end DAGBits


