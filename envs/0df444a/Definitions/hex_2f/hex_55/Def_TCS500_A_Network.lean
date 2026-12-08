-- Prove2me | Definitions.hex_2f.hex_55.Def_TCS500_A_Network
-- name    : TCS500_A_Network
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:46:19.686492+00:00
-- url     : https://prove2.me/theorems/2f551d7c-b9a2-52de-b220-b0d1290ceee0
-- title:
--   TCS500 · Network algorithms, word RAMs and parallel computation
-- statement:
--   Defines network computation, word instructions and parallel machines. Distributed communication and resource bounds are measured in the corresponding execution models.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0524, TCS-4790, TCS-6080, TCS-6499, TCS-6505, TCS-6506, TCS-6537, TCS-6555, TCS-6557, TCS-6585, TCS-6977, TCS-7233, TCS-7261, TCS-7349, TCS-7350, TCS-7351.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Network.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/RAM.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Parallel.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/MPC.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/MPCWords.lean

import Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupA/Network.lean -/
section
/-! A local transition may take arbitrarily many Turing steps, but always terminates.
Port positions determine which neighbor receives each message. Each invocation consumes
an independent tape of private fair bits. No input to the local program contains a global
topology. All previously received messages and all saved information travel in the state. -/
namespace AtlasA
attribute [local instance] Classical.propDecidable
structure NodeReply where
  state : Bits
  send : List Bits
  answer : Option Bits
def NodeReply.code (r : NodeReply) := pair r.state (pair (tuple r.send)
  (match r.answer with | none => [] | some b => true::b))
structure LocalProc where
  machine : TM
  act : Bits → List Bits → (Nat → Bool) → NodeReply
  computes : ∀ state incoming coins, ∃ t r, machine.exec (pair state (tuple incoming)) coins t (initial machine)=some r ∧
    r.output=(act state incoming coins).code
structure Net (n : Nat) where
  g : Graph n
  ports : Fin n → List (Fin n)
  valid : ∀ i, (ports i).Nodup ∧ ∀ j, j ∈ ports i ↔ g i j=true
abbrev Coins (n : Nat) := Nat → Fin n → Nat → Bool
def capMessage (width : Option Nat) (w : Bits) := match width with | none => w | some b => w.take b
def localAt {n} (A : LocalProc) (N : Net n) (init : Fin n → Bits) (w : Option Nat) (coins : Coins n) :
    Nat → Fin n → NodeReply
  | 0, i => A.act (init i) [] (coins 0 i)
  | t+1,i =>
    let last := localAt A N init w coins t
    match (last i).answer with
    | some y => ⟨[],[],some y⟩
    | none =>
      let inbox := (N.ports i).map fun j => capMessage w ((last j).send.getD ((N.ports j).idxOf i) [])
      A.act (last i).state inbox (coins (t+1) i)
def byRound {n} (A : LocalProc) (N : Net n) (init : Fin n → Bits) (w : Option Nat) (T : Nat)
    (ok : (Fin n → Bits) → Prop) (coins : Coins n) :=
  ∃ y, (∀ i, (localAt A N init w coins T i).answer=some (y i)) ∧ ok y
def probable {n} (T : Nat) (event : Coins n → Prop) (p : ℚ) := by
  classical
  exact ∃ q : Nat, let ext := fun (b : Fin (T+1) → Fin n → Fin q → Bool) =>
      fun (t : Nat) (i : Fin n) (j : Nat) => if h : t<T+1 ∧ j<q then b ⟨t,h.1⟩ i ⟨j,h.2⟩ else false
    (∀ (coins : Coins n), event coins ↔ event (ext (fun t i j => coins t.val i j.val))) ∧
    (Nat.card {b : Fin (T+1) → Fin n → Fin q → Bool // event (ext b)} : ℚ) ≥
      p * Nat.card (Fin (T+1) → Fin n → Fin q → Bool)
def protocol {n} (A : LocalProc) (N : Net n) (init : Fin n → Bits) (w : Option Nat) (T : Nat)
    (p : ℚ) (ok : (Fin n → Bits) → Prop) :=
  (∀ coins, byRound A N init w T (fun _ => True) coins) ∧ probable T (byRound A N init w T ok) p
def maxDeg {n} (N : Net n) := (List.ofFn fun i => (N.ports i).length).foldl max 0
def idOK {n} (id : Fin n → Nat) := Function.Injective id ∧ ∀ i, 1 ≤ id i ∧ id i ≤ n^2
def localInput {n} (N : Net n) (id : Fin n → Nat) (params : List Nat) (neighborIds : Bool) (i : Fin n) :=
  natListCode ([n,id i,(N.ports i).length]++params++(if neighborIds then (N.ports i).map id else []))
def independentMIS {n} (g : Graph n) (v : Fin n → Bits) :=
  (∀ i, v i=[true] ∨ v i=[false]) ∧ (∀ i j, g i j=true → ¬(v i=[true] ∧ v j=[true])) ∧
    ∀ i, v i=[false] → ∃ j, g i j=true ∧ v j=[true]
def TCS6506 := ∃ (A : LocalProc) (C : Nat), Deterministic A.machine ∧
  ∀ (n : Nat) (N : Net n) (id : Fin n → Nat), n≥1 → simple N.g → idOK id →
    byRound A N (localInput N id [maxDeg N] true) none (C*logSize n) (independentMIS N.g) (fun _ _ _ => false)
def littleLog (T : Nat → Nat) := ∀ e : ℝ, 0<e → ∃ n₀ : Nat, ∀ n ≥ n₀, (T n : ℝ) ≤ e*Real.logb 2 n
def TCS6499 := ∃ (A : LocalProc) (T : Nat → Nat → Nat), ∀ h ≥ 1, littleLog (T h) ∧
  ∀ (n : Nat) (N : Net n) (id : Fin n → Nat), n≥2 → simple N.g → idOK id →
    protocol A N (localInput N id [maxDeg N,h] true) none (T h n) (1-1/(n:ℚ)^h) (independentMIS N.g)
def logStarFuel : Nat → Nat → Nat
  | 0,_ => 0
  | f+1,n => if n≤1 then 0 else 1+logStarFuel f (n-1).log2.succ
def logStar (n : Nat) := logStarFuel n n
def TCS0524 := ∃ (A : LocalProc) (C : Nat) (e : ℝ), Deterministic A.machine ∧ 0<e ∧ e<1/2 ∧
  ∀ (n Δ : Nat) (N : Net n) (id : Fin n → Nat), n≥1 → 2≤Δ → maxDeg N≤Δ → simple N.g → idOK id →
    byRound A N (localInput N id [Δ] false) none ⌈C*((Δ:ℝ)^(1/2-e)+logStar n)⌉₊
      (fun y => ∃ color : Fin n → Fin (Δ+1), (∀ i, y i=bin ((color i).val+1)) ∧
        ∀ i j, N.g i j=true → color i≠color j) (fun _ _ _ => false)

noncomputable def diameter {n} (g : Graph n) := sSup {k : Nat | ∃ i j, k=distance g i j}
noncomputable def weightedDist {n} (g : Graph n) (w : Fin n → Fin n → Nat) (i j : Fin n) :=
  sInf {k : Nat | ∃ v, walk g i j v ∧ k=(((i::v).zip v).map fun (a,b) => w a b).sum}
def weightedInput {n} (N : Net n) (id : Fin n → Nat) (w : Fin n → Fin n → Nat) (params : List Nat) (i : Fin n) :=
  natListCode ([n,id i]++params++[(N.ports i).length]++(N.ports i).flatMap fun j => [id j,w i j])
def weightsOK {n} (b : Nat) (g : Graph n) (w : Fin n → Fin n → Nat) := ∀ i j, g i j=true → w i j=w j i ∧ w i j≤n^b
def TCS6555 := ∀ b ≥ 1, ∃ (A : LocalProc) (B K c : Nat), ∀ (n : Nat) (N : Net n) (id : Fin n → Nat)
    (w : Fin n → Fin n → Nat) (s : Fin n), 2≤n → simple N.g → connected N.g → idOK id → weightsOK b N.g w →
  protocol A N (weightedInput N id w [b,id s]) (some (B*logSize n)) (K*(Nat.sqrt n+diameter N.g)*logSize n^c)
    (1-1/(n:ℚ)^3) (fun y => ∀ i, y i=bin (weightedDist N.g w s i))
def TCS6080 := ∀ b ≥ 1, ∃ (A : LocalProc) (B K : Nat), ∀ (n : Nat) (N : Net n)
    (id : Equiv.Perm (Fin n)) (w : Fin n → Fin n → Nat), 2≤n → simple N.g → connected N.g → weightsOK b N.g w →
  protocol A N (weightedInput N (fun i => (id i).val+1) w [b]) (some (B*logSize n)) (K*n) (2/3)
    (fun y => ∀ i, y i=natListCode (List.ofFn fun j => weightedDist N.g w i (id.symm j)))

def cliqueNet (n : Nat) : Net n where
  g i j := decide (i≠j)
  ports i := (List.finRange n).filter (fun j => i≠j)
  valid i := by exact ⟨(List.nodup_finRange n).filter _, by simp⟩
def cliqueInit {n} (g : Graph n) (i : Fin n) := codeNat n ++ codeNat (i.val+1) ++ List.ofFn (g i)
def cliqueAnswer {n} (A : LocalProc) (g : Graph n) (i : Fin n) (t : Nat) :=
  (localAt A (cliqueNet n) (cliqueInit g) (some ((n-1).log2+1)) (fun _ _ _ => false) t i).answer
def TCS6557 := ∃ L, P L ∧ ∀ A : LocalProc, Deterministic A.machine →
  (∀ (n : Nat) (h : 2≤n) (g : Graph n), simple g → ∃ t, cliqueAnswer A g ⟨0,by omega⟩ t=some [decide (L (matrix g))]) →
  ∀ B ≥ 1, ∃ N : Nat, ∀ (n : Nat) (hn : max 2 N≤n), ∃ g : Graph n, simple g ∧ cliqueAnswer A g ⟨0,by have := Nat.le_max_left 2 N; omega⟩ B=none
end AtlasA
end


/- Source: Atlas500/GroupA/RAM.lean -/
section
/-! The finite word instruction interpreter extends the TCS-0557 pilot with a separate read-only input, a sequential word output, a high product word, and selectable randomness. -/
namespace AtlasA.RAM
inductive Bin where
  | add | sub | mul | quot | rem | band | bor | bxor | shl | shr

def Bin.eval {w : Nat} (op : Bin) (a b : BitVec w) : BitVec w :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b
  | .quot => if b = 0 then 0 else a.udiv b
  | .rem => if b = 0 then 0 else a.umod b
  | .band => a &&& b
  | .bor => a ||| b
  | .bxor => a ^^^ b
  | .shl => if b.toNat ≥ w then 0 else a.shiftLeft b.toNat
  | .shr => if b.toNat ≥ w then 0 else a.ushiftRight b.toNat

/-- Register and instruction numbers are fixed literals in a finite program.
Only words held in registers can address the input or working memory. -/
inductive Instr where
  | lit (dst value : Nat)
  | copy (dst src : Nat)
  | invert (dst src : Nat)
  | binary (op : Bin) (dst lhs rhs : Nat)
  | load (dst addr : Nat)
  | store (addr src : Nat)
  | jump (label : Nat)
  | ifEq (lhs rhs label : Nat)
  | ifLt (lhs rhs label : Nat)
  | random (dst : Nat)
  | loadWide (dst : Nat) (addr : List Nat)
  | storeWide (addr : List Nat) (src : Nat)
  | mulHigh (dst lhs rhs : Nat)
  | bit (dst : Nat)
  | input (dst addr : Nat)
  | emit (src : Nat)
  | halt (verdict : Bool)

abbrev Program := List Instr

structure State (w : Nat) where
  pc : Nat
  outRev : List (BitVec w)
  reg : Nat → BitVec w
  input : BitVec w → BitVec w
  limit : Nat
  mem : Nat → BitVec w

inductive Action (w : Nat) where
  | halt (verdict : Bool)
  | go (next : State w)
  | draw (next : BitVec w → State w)

def step {w : Nat} (P : Program) (s : State w) : Action w :=
  let writeReg (i : Nat) (v : BitVec w) : State w :=
    { s with pc := s.pc + 1, reg := fun j => if j = i then v else s.reg j }
  let branch (condition : Bool) (label : Nat) : Action w :=
    .go { s with pc := if condition then label else s.pc + 1 }
  let address (rs : List Nat) := rs.foldl (fun a i => a*2^w+(s.reg i).toNat) 0
  match P[s.pc]? with
  | none => .go s
  | some (.halt b) => .halt b
  | some (.emit j) => .go {s with pc := s.pc + 1, outRev := s.reg j :: s.outRev}
  | some (.lit d v) => .go (writeReg d (BitVec.ofNat w v))
  | some (.copy d i) => .go (writeReg d (s.reg i))
  | some (.invert d i) => .go (writeReg d (~~~(s.reg i)))
  | some (.binary op d i j) =>
    match op with
    | .quot | .rem => if s.reg j=0 then .go s else .go (writeReg d (op.eval (s.reg i) (s.reg j)))
    | _ => .go (writeReg d (op.eval (s.reg i) (s.reg j)))
  | some (.load d i) => if s.limit≠0 ∧ s.limit≤(s.reg i).toNat then .go s else .go (writeReg d (s.mem (s.reg i).toNat))
  | some (.store i j) => if s.limit≠0 ∧ s.limit≤(s.reg i).toNat then .go s else
      .go { s with pc := s.pc + 1, mem := fun a => if a = (s.reg i).toNat then s.reg j else s.mem a }
  | some (.jump l) => branch true l
  | some (.ifEq i j l) => branch (s.reg i == s.reg j) l
  | some (.ifLt i j l) => branch ((s.reg i).ult (s.reg j)) l
  | some (.loadWide d rs) => if address rs<s.limit then .go (writeReg d (s.mem (address rs))) else .go s
  | some (.storeWide rs j) => if address rs<s.limit then
      .go {s with pc := s.pc+1, mem := Function.update s.mem (address rs) (s.reg j)}
    else .go s
  | some (.input d i) => .go (writeReg d (s.input (s.reg i)))
  | some (.mulHigh d i j) => .go (writeReg d (BitVec.ofNat w (((s.reg i).toNat*(s.reg j).toNat)/2^w)))
  | some (.bit d) => .draw (fun v => writeReg d (BitVec.ofNat w (v.toNat%2)))
  | some (.random d) => .draw (writeReg d)

def init (w : Nat) (xs initRegs : List Nat) : State w :=
  ⟨0,[],fun i => BitVec.ofNat w (initRegs.getD i 0), fun i => BitVec.ofNat w (xs.getD i.toNat 0), 0, fun _ => 0⟩
def run {w} (p : Program) : (t : Nat) → (Fin t → BitVec w) → State w → Option (Bool × List Nat)
  | 0,_,_ => none
  | t+1,r,s => match step p s with
    | .halt b => some (b,s.outRev.reverse.map BitVec.toNat)
    | .go u => run p t (fun i => r i.succ) u
    | .draw f => run p t (fun i => r i.succ) (f (r 0))
noncomputable def tested {w} (p : Program) (t : Nat) (s : State w) (ok : Bool → List Nat → Prop) : Prop := by
  classical
  let good (r : Fin t → Fin (2^w)) := ∃ b y, run p t (fun i => BitVec.ofNat w (r i).val) s=some (b,y) ∧ ok b y
  exact (∀ r, (run p t r s).isSome) ∧ 2*Fintype.card (Fin t → Fin (2^w)) ≤ 3*(Finset.univ.filter good).card
/-- A bit-randomized RAM receives one independent fair bit at a draw.
Using bits at instruction times is equivalent to skipping unused fresh bits. -/
noncomputable def testedBits {w} (p : Program) (t : Nat) (s : State w)
    (ok : Bool → List Nat → Prop) : Prop := by
  classical
  let execute := fun (r : Fin t → Bool) => run p t (fun i => BitVec.ofNat w (r i).toNat) s
  let good := fun r => ∃ b y, execute r=some (b,y) ∧ ok b y
  exact (∀ r, (execute r).isSome) ∧
    2*Fintype.card (Fin t → Bool) ≤ 3*(Finset.univ.filter good).card
def restricted (allowWide allowWord allowBit allowDiv allowMul : Bool) (p : Program) :=
  ∀ i ∈ p, match i with
    | .mulHigh .. | .loadWide .. | .storeWide .. => allowWide=true | .random .. => allowWord=true | .bit .. => allowBit=true
    | .binary .quot .. | .binary .rem .. => allowDiv=true | .binary .mul .. => allowMul=true | _ => True
def clog (n : Nat) := if n≤1 then 0 else (n-1).log2+1
def packed (w : Nat) (xs : Bits) := (List.range ((xs.length+w-1)/w)).map fun j =>
  unsigned ((List.range w).map fun k => xs.getD (j*w+k) false)
def capped {w} (p : Program) : Nat → State w → Rat
  | 0,_ => 0
  | f+1,s => match step p s with
    | .halt _ => 1 | .go u => 1+capped p f u
    | .draw b => 1 + ((List.range (2^w)).map fun k => capped p f (b (BitVec.ofNat w k))).sum/(2^w : Nat)

def detOut {w} (p : Program) (t : Nat) (s : State w) (ok : List Nat → Prop) :=
  ∃ b y, run p t (fun _ => 0) s=some (b,y) ∧ ok y
def inv {n} (π : Equiv.Perm (Fin n)) :=
  (Finset.univ.filter (fun (e : Fin n × Fin n) => e.1<e.2 ∧ π e.2<π e.1)).card
def TCS7351 := ∃ (p : Program) (C d : Nat), d≥3 ∧ restricted false false false true true p ∧
  ∀ n ≥ 2, ∀ π : Equiv.Perm (Fin n), detOut p (C*n)
    (init (d*clog (n+2)) (n::List.ofFn fun i => (π i).val+1) []) (fun y => y=[inv π])
def dfaWords {a n} (D : DFA a n) := [n,D.initial.val] ++
  (List.ofFn fun i => List.ofFn fun j => (D.step i j).val).flatten ++ (List.ofFn fun i => (D.final i).toNat)
def TCS7261 := ∀ a ≥ 2, ∃ (p : Program) (C N : Nat), N≥a ∧ restricted false false false false true p ∧
  ∀ n ≥ N, ∀ D : DFA a n, detOut p (C*n) (init (clog ((n+2)^2)) (dfaWords D) []) fun y =>
    ∃ (m : Nat) (B : DFA a m), y=dfaWords B ∧ (∀ w, B.accepts w ↔ D.accepts w) ∧
      ∀ (l : Nat) (E : DFA a l), (∀ w, E.accepts w ↔ D.accepts w) → m≤l

def attainable (xs : List Nat) (t : Nat) := Finset.univ.filter (fun s : Fin (t+1) =>
  ∃ I : Finset (Fin xs.length), (∑ j ∈ I, xs[j])=s.val)
def TCS7350 := ∃ (p : Program) (d C k : Nat), 1≤d ∧ restricted false true false true true p ∧
  ∀ (xs : List Nat) (t : Nat), xs.length≥1 → 1≤t → (∀ v ∈ xs, 1≤v ∧ v≤t) →
    let w := d*clog (xs.length+t+2)
    let S := attainable xs t
    tested p (C*(xs.length+S.card)*clog (xs.length+t+2)^k) (init w ([xs.length,t]++xs) [w]) fun _ y =>
      y.Nodup ∧ ∀ j, j ∈ y ↔ ∃ z ∈ S, j=z.val
def TCS4790 := ∃ (p : Program) (d C k : Nat) (e : ℝ), 0<d ∧ 0<C ∧ 1≤k ∧ 0<e ∧ e<1/2 ∧ restricted false true false true true p ∧
  ∀ (xs : List Nat) (t : Nat), xs.length≥1 → (∀ v ∈ xs, 0<v) →
    let b := [xs.length,t].flatMap codeNat ++ xs.flatMap codeNat
    let w := d*(xs.length+clog (b.length+2))
    tested p ⌊C*(2:ℝ)^((1/2-e)*xs.length)*b.length^k⌋₊ (init w (b.map Bool.toNat) [b.length]) fun verdict _ =>
      (verdict=true ↔ ∃ I : Finset (Fin xs.length), ∑ i ∈ I, xs[i]=t)
def tour {n} (w : Fin n → Fin n → Nat) (π : Equiv.Perm (Fin n)) (hn : 0<n) :=
  ∑ i, w (π i) (π ⟨(i.val+1)%n,Nat.mod_lt _ hn⟩)
def TCS7233 := ∃ (p : Program) (B K k : Nat) (e : ℝ), B≥2 ∧ 0<K ∧ 1≤k ∧ 0<e ∧ e<1 ∧ restricted false false true true true p ∧
  ∀ (n : Nat) (hn : 0<n) (a : Fin n → Fin n → Nat), 3≤n → (∀ i j, a i j=a j i) →
    let b := codeNat n ++ ((List.finRange n).flatMap fun i => ((List.finRange n).filter (i<·)).flatMap fun j => codeNat (a i j))
    let w := B*(n+clog (b.length+2))
    testedBits p ⌊K*(2-e)^n*(n+b.length)^k⌋₊ (init w (packed w b) [b.length]) fun _ y =>
      ∃ π : Equiv.Perm (Fin n), y=packed w ((List.ofFn fun i => fixed n.log2.succ ((π i).val+1)).flatten) ∧
        ∀ σ, tour a π hn≤tour a σ hn

inductive BF | var (i : Nat) | const (b : Bool) | neg (p : BF) | both (p q : BF) | either (p q : BF)
def BF.enc : BF → Bits
  | .var i => codeNat 0 ++ codeNat i | .const b => codeNat 1 ++ [b]
  | .neg p => codeNat 2 ++ p.enc | .both p q => codeNat 3 ++ p.enc ++ q.enc | .either p q => codeNat 4 ++ p.enc ++ q.enc
def BF.vars : BF → List Nat
  | .var i => [i] | .const _ => [] | .neg p => p.vars | .both p q | .either p q => p.vars++q.vars
def BF.val (v : Nat → Bool) : BF → Bool
  | .var i => v i | .const b => b | .neg p => !(p.val v) | .both p q => p.val v && q.val v | .either p q => p.val v || q.val v
def TCS6977 := ¬ ∃ (p : Program) (B C k : Nat), B≥1 ∧ restricted false false false false false p ∧
  ∀ b : Bits, let w := B*clog (b.length+2)
    ∃ y out, run p (C*(b.length+1)*clog (b.length+2)^k) (fun _ => 0) (init w (packed w b) [b.length])=some (y,out) ∧
      (y=true ↔ ∃ f : BF, f.enc=b ∧ (∀ v ∈ f.vars, 1≤v ∧ v≤b.length) ∧ ∃ v, f.val v=true)
def TCS6537 := ∃ (p : Program) (C a : Nat), restricted true true false true true p ∧ ∀ n ≥ 2,
  ∀ w ≥ clog (n+1), ∀ xs : List Nat, xs.length=n → (∀ x ∈ xs, x<2^w) →
    let s := { init w xs [n,w] with limit := (n+1)^(a+1) }
    (∀ T coins b y, run p T coins s=some (b,y) → y.Perm xs ∧ y.Pairwise (·≤·)) ∧
      ∀ T, capped p T s≤(C*n : Nat)

def boundedRat (b : Nat) (r : RawQ) := 0<r.2 ∧ r.1.natAbs.log2+1≤b ∧ r.2.log2+1≤b
noncomputable def sqnorm {n} (x : Fin n → ℝ) := ∑ i, x i^2
abbrev Entry (n : Nat) := Fin n × Fin n × RawQ
noncomputable def sparseMat {n} (es : List (Entry n)) (i j : Fin n) :=
  (es.map fun e => if e.1=i ∧ e.2.1=j then rawQVal e.2.2 else 0).sum
noncomputable def product {n} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) := ∑ j, A i j*x j
def TCS6585 := ∀ c ≥ 1, ∃ (alg : Program) (C K d : Nat), 0<C ∧ 0<K ∧ restricted false true false true true alg ∧
  ∀ (n p : Nat) (es : List (Entry n)) (b : Fin n → RawQ), 2≤n → 1≤p → p≤c*clog n →
  (es.map fun e => (e.1,e.2.1)).Nodup → (∀ e ∈ es, boundedRat (c*clog n) e.2.2 ∧ e.2.2.1≠0) →
  (∀ i, boundedRat (c*clog n) (b i)) → (∃ i, (b i).1≠0) →
  let A := sparseMat es
  (∃ l : ℝ, 0<l ∧ ∀ x : Fin n → ℝ, l^2*sqnorm x ≤ sqnorm (product A x) ∧
    sqnorm (product A x) ≤ ((n:ℝ)^c*l)^2*sqnorm x) →
  let input := [n,es.length,p].flatMap codeNat ++ (es.flatMap fun e => codeNat (e.1.val+1) ++ codeNat (e.2.1.val+1) ++ rawQCode e.2.2) ++
      (List.ofFn fun i => rawQCode (b i)).flatten
  let w := K*clog (n+2)
  tested alg (C*es.length*clog (n+2)^d) (init w (packed w input) [input.length]) fun _ y =>
    ∃ x : Fin n → RawQ, (∀ i, 0<(x i).2) ∧ y=packed w (codeNat n ++ (List.ofFn fun i => rawQCode (x i)).flatten) ∧
      4^p * sqnorm (fun i => product A (fun j => rawQVal (x j)) i - rawQVal (b i)) ≤ sqnorm (fun i => rawQVal (b i))
end AtlasA.RAM
end


/- Source: Atlas500/GroupA/Parallel.lean -/
section
namespace AtlasA.PRAM
inductive Instr where
  | lit (d v : Nat) | copy (d v : Nat) | invert (d v : Nat) | binary (op : RAM.Bin) (d a b : Nat)
  | read (dst addr : Nat) | write (addr src : Nat) | jump (target : Nat) | lt (a b target : Nat)
  | coin (dst : Nat) | spawn (idReg target : Nat) | stop
abbrev Proc (w : Nat) := Nat × (Nat → BitVec w)
structure Shared (w : Nat) where
  procs : Fin (2^w) → Option (Proc w)
  mem : Fin (2^w) → BitVec w
  written : Fin (2^w) → Bool
  work : Nat
structure Effect (w : Nat) where
  localState : Option (Proc w)
  put : Option (Fin (2^w) × BitVec w)
  wake : Option (Fin (2^w) × Nat)
def action {w} (p : List Instr) (m : Fin (2^w) → BitVec w) (s : Option (Proc w)) (coin : BitVec w) : Effect w :=
  match s with
  | none => ⟨none,none,none⟩
  | some (pc,r) =>
    let localStep:=fun next regs => (⟨some (next,regs),none,none⟩ : Effect w)
    let set:=fun d v => localStep (pc+1) (Function.update r d v)
    match p[pc]? with
    | none => localStep pc r | some .stop => ⟨none,none,none⟩
    | some (.lit d v) => set d (BitVec.ofNat w v) | some (.copy d v) => set d (r v)
    | some (.invert d v) => set d (~~~(r v))
    | some (.binary op d a b) => match op with
      | .quot | .rem => if r b=0 then localStep pc r else set d (op.eval (r a) (r b))
      | _ => set d (op.eval (r a) (r b))
    | some (.read d a) => set d (m (r a).toFin)
    | some (.write a v) => ⟨some (pc+1,r),some ((r a).toFin,r v),none⟩
    | some (.jump l) => localStep l r | some (.lt a b l) => localStep (if (r a).ult (r b) then l else pc+1) r
    | some (.coin d) => set d coin
    | some (.spawn i l) => ⟨some (pc+1,r),none,some ((r i).toFin,l)⟩
def beginProc {w} (i : Fin (2^w)) (label : Nat) : Proc w := (label,fun j => if j=0 then BitVec.ofNat w i.val else 0)
/-- Only processor 0 is active. Every subsequent activation must be the effect
of an actual spawn instruction; round charges the issuing processor. -/
def start (w : Nat) (input : List Nat) : Shared w := ⟨fun i=>if i.val=0 then some (beginProc i 0) else none,
  fun i=>BitVec.ofNat w (input.getD i.val 0),fun _=>false,1⟩
def round {w} (p : List Instr) (s : Shared w) (coin : Fin (2^w) → Fin (2^w)) : Shared w :=
  let ids:=List.finRange (2^w)
  let act:=fun i => action p s.mem (s.procs i) (BitVec.ofNat w (coin i).val)
  let writer:=fun i => ids.findSome? fun j => (act j).put.bind fun (k,v) => if k=i then some v else none
  let wake:=fun i => ids.findSome? fun j => (act j).wake.bind fun (k,l) => if k=i then some (beginProc i l) else none
  ⟨fun i => if (s.procs i).isSome then (act i).localState else wake i,
   fun i => (writer i).getD (s.mem i),fun i => (writer i).isSome || s.written i,
   s.work+ids.countP (fun i => (s.procs i).isSome)⟩
def run {w} (p : List Instr) (s : Shared w) (coins : Nat → Fin (2^w) → Fin (2^w)) : Nat → Shared w
  | 0 => s | t+1 => round p (run p s coins t) (coins t)
abbrev Arc (n : Nat) := Fin n × Fin n × Nat
def netFlow {n} (es : List (Arc n)) (f : Fin es.length → Nat) (v : Fin n) : Int :=
  (∑ i : Fin es.length, if es[i].1=v then (f i:Int) else 0) -
  (∑ i : Fin es.length, if es[i].2.1=v then (f i:Int) else 0)
def flow {n} (es : List (Arc n)) (s t : Fin n) (f : Fin es.length → Nat) :=
  (∀ i, f i≤es[i].2.2) ∧ ∀ v, v≠s → v≠t → netFlow es f v=0
def TCS7349 := ∀ a ≥ 1, ∃ (P : List Instr) (B C : Nat) (h : Nat → Nat), a+3≤B ∧ 1≤C ∧
  (∀ m ≥ 2, 1≤h m) ∧ (∀ δ : ℝ, 0<δ → ∃ N : Nat, ∀ m ≥ N, (h m:ℝ)≤(m:ℝ)^δ) ∧
  ∀ (n : Nat) (es : List (Arc n)) (s t : Fin n), 2≤n → s≠t →
    (es.map fun e=>(e.1,e.2.1)).Nodup → (∀ e ∈ es, e.1≠e.2.1 ∧ e.2.2≤n^a) →
    let w:=B*RAM.clog (n+2); let N:=n+es.length; let depth:=C*h N
    let x:=[n,es.length,s.val+1,t.val+1] ++ es.flatMap fun (u,v,k)=>[u.val+1,v.val+1,k]
    let finish:=fun (coins : Fin depth → Fin (2^w) → Fin (2^w)) => run P (start w x)
      (fun j => if hj:j<depth then coins ⟨j,hj⟩ else fun _=>0) depth
    let ok:=fun r : Shared w => ∃ f, flow es s t f ∧ (∀ g, flow es s t g → netFlow es g s≤netFlow es f s) ∧
      ∀ i : Fin es.length, ∃ j : Fin (2^w), j.val=x.length+i.val ∧ r.written j=true ∧ (r.mem j).toNat=f i
    (∀ coins, let r:=finish coins; (∀ j, r.procs j=none) ∧ r.work≤C*N*h N) ∧
    3*Nat.card {c // ok (finish c)}≥2*Nat.card (Fin depth → Fin (2^w) → Fin (2^w))
end AtlasA.PRAM
end


/- Source: Atlas500/GroupA/MPC.lean -/
section
namespace AtlasA.MPC
attribute [local instance] Classical.propDecidable
structure Reply where
  saved : Bits
  sends : List (Nat × Nat)
  decision : Option Bool
def Reply.code (r : Reply) := tuple [r.saved,tuple (r.sends.map (fun (dst,w) => pair (bin dst) (bin w))),
  r.decision.toList]
structure Alg where
  M : TM
  evaluate : Bits → (Nat→Bool) → Reply
  correct : ∀ x ω, ∃ t r, M.exec x ω t (initial M)=some r ∧ r.output=(evaluate x ω).code
structure Local where
  saved : Bits
  inbox : List (Nat × Nat)
  decided : Option Bool
def zeroState (mem : Bits) : Local := ⟨mem,[],none⟩
def args (n p h B i : Nat) (s : Local) := tuple [natListCode [n,p,h,B,i],s.saved,
  tuple (s.inbox.map fun (j,x) => pair (bin j) (bin x))]
def tape {p} (ω : Coins (p+1)) (t : Nat) (i : Fin p) (j : Nat) :=
  if j%2=0 then ω 0 (Fin.last p) (j/2) else ω t i.castSucc (j/2)
def replies {p} (A : Alg) (n h B t : Nat) (s : Fin p → Local) (ω : Coins (p+1)) (i : Fin p) :=
  A.evaluate (args n p h B i.val (s i)) (tape ω t i)
def deliver {p} (rs : Fin p → Reply) (i : Fin p) := (List.finRange p).flatMap fun j =>
  (rs j).sends.filterMap fun (k,w) => if k=i.val then some (j.val,w) else none
def localStates {p} (A : Alg) (n h B : Nat) (mem : Fin p → Bits) (ω : Coins (p+1)) : Nat → Fin p → Local
  | 0,i => zeroState (mem i)
  | t+1,i => let prev:=localStates A n h B mem ω t; let rs:=replies A n h B t prev ω
             ⟨(rs i).saved,deliver rs i,(prev i).decided.or (rs i).decision⟩
def withinRound {p} (A : Alg) (n h B cap : Nat) (mem : Fin p → Bits) (ω : Coins (p+1)) (t : Nat) :=
  let s:=localStates A n h B mem ω t; let rs:=replies A n h B t s ω; let w:=B*RAM.clog (n+2)
  ∀ i, let output:=rs i; let x:=args n p h B i.val (s i)
    (∀ e ∈ output.sends, e.1<p ∧ e.2<2^w) ∧ 2*output.sends.length≤cap ∧ 2*(deliver rs i).length≤cap ∧
    ∃ fuel r, A.M.exec x (tape ω t i) fuel (initial A.M)=some r ∧
      r.work*(A.M.symbols.log2+1)+r.output.length+x.length≤cap*w
def cycleType {n} (g : Graph n) := simple g ∧ (∀ i, ((List.finRange n).filter (fun j => g i j)).length=2) ∧
  (connected g ∨ ∀ i, Nat.card {j // reachable g i j}=n/2)
def placement {n p} (g : Graph n) (cap : Nat) (x : Fin p → List (Fin n × Fin n)) :=
  (∀ i, 2*(x i).length≤cap) ∧ ((List.ofFn x).flatten.map fun (i,j) => (min i j,max i j)).Perm (undirectedList g)
def placementBits {n p} (x : Fin p → List (Fin n × Fin n)) (i : Fin p) :=
  (x i).flatMap fun (u,v) => codeNat (u.val+1)++codeNat (v.val+1)
noncomputable def processors (δ : ℚ) (n : Nat) := max 1 ⌈(n:ℝ)^(1-(δ:ℝ))⌉₊
noncomputable def capacity (δ : ℚ) (n K : Nat) := K*⌈(n:ℝ)^(δ:ℝ)⌉₊
def done {p} (hp : 0<p) (A : Alg) (n h B : Nat) (x : Fin p → Bits) (ω : Coins (p+1)) (t : Nat) :=
  let s:=localStates A n h B x ω t
  (s ⟨0,hp⟩).decided.or (replies A n h B t s ω ⟨0,hp⟩).decision
def TCS6505 := ∀ (δ : ℚ) (A : Alg) (K B : Nat → Nat) (T : Nat → Nat → Nat), 0<δ → δ<1 →
  (∀ h ≥ 1, 4≤K h ∧ 2≤B h ∧ ∀ n ≥ 6, Even n →
    let p:=processors δ n; let cap:=capacity δ n (K h); have hp : 0<p := Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_left ..)
    ∀ (g : Graph n) (init : Fin p → List (Fin n × Fin n)), cycleType g → placement g cap init →
    let x:=placementBits init
    (∀ ω, ∃ t≤T h n, (done hp A n h (B h) x ω t).isSome ∧ ∀ j≤t, withinRound A n h (B h) cap x ω j) ∧
    probable (T h n) (fun ω => done hp A n h (B h) x ω (T h n)=some (decide (connected g))) (1-1/(n:ℚ)^h)) →
  ∀ h ≥ 1, ∃ (c : ℝ) (N : Nat), 0<c ∧ ∀ n ≥ max N 6, Even n → c*Real.logb 2 n≤T h n
end AtlasA.MPC
end


/- Source: Atlas500/GroupA/MPCWords.lean -/
section
/-! Word-addressed MPC. A local invocation has exactly cap writable words,
including its retained state, input/inbox and outgoing queue. The shared tape
is one persistent read-only bit string. Its index can occupy multiple resident
words. Each private draw uses an independent fresh fair bit. -/
namespace AtlasA.MPCWords
open Classical
noncomputable section
inductive Instr where
  | literal (dst k : Nat) | param (dst field : Nat) | copy (dst src : Nat)
  | load (dst address : Nat) | store (address src : Nat)
  | arithmetic (op : RAM.Bin) (dst a b : Nat) | invert (dst a : Nat)
  | jump (target : Nat) | lt (a b target : Nat)
  | paramChunk (dst field chunk : Nat) | header (dst addr : Nat)
  | wideLoad (dst base count : Nat) | wideStore (base count src : Nat)
  | privateBit (dst : Nat) | publicBit (dst base length : Nat)
  | send (recipient base length : Nat)
  | yieldRound (savedCount : Nat) (verdict : Option Bool)
abbrev Message (w : Nat) := Nat × List (BitVec w)
def frame {w} (a : Nat) (bs : List (BitVec w)) := BitVec.ofNat w a :: bs
structure CPU (w : Nat) where
  pc : Nat
  mem : Nat → BitVec w
  isHeader : Nat → Bool
  queue : List (Message w)
  used : Nat
structure Reply (w : Nat) where
  saved : List (BitVec w)
  queue : List (Message w)
  verdict : Option Bool
inductive Step (w : Nat) where | next (s : CPU w) | finish (r : Reply w)
def advance {w} (P : List Instr) (params : List Nat) (p cap : Nat) (pub : Nat → Bool) (bit : Bool) (s : CPU w) : Option (Step w) := do
  let pc:=s.pc+1; let available:=cap-s.used
  let atCell := fun j => if j<available then some (s.mem j) else none
  let addr := fun j => (atCell j).map BitVec.toNat
  let put := fun j v => if j<available then some (Step.next {s with pc,mem:=Function.update s.mem j v,isHeader:=Function.update s.isHeader j false}) else none
  let slice := fun a l => if a+l≤available then some ((List.range l).map fun j=>s.mem (a+j)) else none
  let wide := fun i j => do
    let data ← slice (← addr i) (← addr j)
    pure (data.foldl (fun z b=>z*2^w+b.toNat) 0)
  match ← P[s.pc]? with
  | .literal d k => put d (BitVec.ofNat w k)
  | .param d i => put d (BitVec.ofNat w (params.getD i 0))
  | .paramChunk d f j => put d (BitVec.ofNat w ((params.getD f 0) / 2^(w*(←addr j))))
  | .header d j => let i ← addr j; guard (i<available); put d (BitVec.ofNat w (s.isHeader i).toNat)
  | .wideLoad d i j => put d (←atCell (←wide i j))
  | .wideStore i j k => put (←wide i j) (←atCell k)
  | .copy d i => put d (← atCell i)
  | .load d i => put d (← atCell (← addr i))
  | .store i j => put (← addr i) (← atCell j)
  | .invert d i => put d (~~~(← atCell i))
  | .arithmetic op d i j =>
    let x ← atCell i; let y ← atCell j
    match op with | .quot | .rem => if y=0 then none else put d (op.eval x y) | _ => put d (op.eval x y)
  | .jump j => some (.next {s with pc:=j})
  | .lt i j l => some (.next {s with pc:=if (← atCell i).ult (← atCell j) then l else pc})
  | .privateBit d => put d (BitVec.ofNat w bit.toNat)
  | .publicBit d i j =>
    let position ← wide i j
    put d (BitVec.ofNat w (pub position).toNat)
  | .send i j k =>
    let dst ← addr i; let a ← addr j; let len ← addr k
    let data ← slice a len
    let cost:=1+len
    if 1≤dst ∧ dst≤p ∧ cost≤available then some (.next {s with pc,queue:=s.queue++[(dst-1,data)],used:=s.used+cost}) else none
  | .yieldRound k verdict =>
    let len ← addr k
    some (.finish ⟨←slice 0 len,s.queue,verdict⟩)
def cpuRun {w} (P : List Instr) (params : List Nat) (p cap : Nat) (pub priv : Nat → Bool) :
    Nat → Nat → CPU w → Option (Reply w)
  | 0,_,_ => none
  | fuel+1,j,s => do match ←advance P params p cap pub (priv j) s with
                       | .next z => cpuRun P params p cap pub priv fuel (j+1) z
                       | .finish r => some r
structure Local (w : Nat) where
  cells : List (BitVec w)
  headers : List Bool
  savedLength : Nat
  verdict : Option Bool
def invoke {w} (P : List Instr) (pars : List Nat) (p cap : Nat) (pub priv : Nat → Bool) (s : Local w) : Option (Reply w) := by
  classical
  let go:=fun fuel => cpuRun P (pars++[s.savedLength,s.cells.length]) p cap pub priv fuel 0 ⟨0,fun j=>s.cells.getD j 0,fun j=>s.headers.getD j false,[],0⟩
  exact if s.cells.length>cap then none else if h : ∃ fuel, (go fuel).isSome then go (Nat.find h) else none
def next {w p} (P : List Instr) (n h B cap t : Nat) (ω : Coins (p+1)) (s : Fin p → Local w) :
    Option (Fin p → Local w) := by
  classical
  let result:=fun i : Fin p => invoke P [n,p,h,B,i.val+1] p cap (ω 0 (Fin.last p)) (ω t i.castSucc) (s i)
  if all : ∀ i, (result i).isSome then
    let rep:=fun i => (result i).get (all i)
    let incoming:=fun i : Fin p => (List.finRange p).flatMap fun j=> (rep j).queue.flatMap fun (k,data) =>
      if k=i.val then frame (j.val+1) data else []
    let headers:=fun i : Fin p => (List.finRange p).flatMap fun j=>(rep j).queue.flatMap fun (k,data) =>
      if k=i.val then true::List.replicate data.length false else []
    let load:= fun i : Fin p => (rep i).saved++incoming i
    exact if ∀ i : Fin p, (load i).length≤cap then some (fun i=>
      ⟨load i,List.replicate (rep i).saved.length false ++ headers i,(rep i).saved.length,(s i).verdict.or (rep i).verdict⟩) else none
  else exact none
def run {w p} (P : List Instr) (n h B cap : Nat) (ω : Coins (p+1)) (x : Fin p → List (BitVec w)) :
    Nat → Option (Fin p → Local w)
  | 0 => some fun i=>⟨x i,[],(x i).length,none⟩
  | t+1 => (run P n h B cap ω x t).bind (next P n h B cap t ω)
def answer {w p} (P : List Instr) (n h B cap : Nat) (hp : 0<p) (x : Fin p → List (BitVec w)) (ω : Coins (p+1)) (t : Nat) :=
  (run P n h B cap ω x t).bind fun s=>(s ⟨0,hp⟩).verdict

/-- Word width can vary with the requested confidence, but its choice must
come from one finite computable rule, not an arbitrary advice sequence. -/
def uniformWidth (B : Nat → Nat) := ∃ F, Computed F ∧ ∀ h ≥ 1, F (bin h)=bin (B h)
def TCS6505 := ∀ (δ : ℚ) (P : List Instr) (K B : Nat → Nat) (T : Nat → Nat → Nat), 0<δ → δ<1 → uniformWidth B →
  (∀ h ≥ 1, 4≤K h ∧ 2≤B h ∧ ∀ n ≥ 6, Even n →
    let p:=MPC.processors δ n; let cap:=MPC.capacity δ n (K h); let w:=B h*RAM.clog (n+2)
    have hp : 0<p := Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_left ..)
    ∀ (g : Graph n) (init : Fin p → List (Fin n × Fin n)), MPC.cycleType g → MPC.placement g cap init →
    let x:=fun i : Fin p => (init i).flatMap fun (u,v)=>[BitVec.ofNat w (u.val+1),BitVec.ofNat w (v.val+1)]
    let out:=answer P n h (B h) cap hp x
    (∀ ω, ∃ j≤T h n, (out ω j).isSome) ∧
    probable (T h n) (fun ω=>∃ j≤T h n, out ω j=some (decide (connected g))) (1-1/(n:ℚ)^h)) →
  ∀ h ≥ 1, ∃ (c : ℝ) (N : Nat), 0<c ∧ ∀ n ≥ max N 6, Even n → c*Real.logb 2 n≤T h n
end
end AtlasA.MPCWords
end


/-- The TCS-6977 predicate from this collection of definitions. -/
noncomputable def TCS500_A_Network := @AtlasA.RAM.TCS6977


