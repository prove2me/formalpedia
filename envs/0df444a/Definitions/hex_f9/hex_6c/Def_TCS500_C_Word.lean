-- Prove2me | Definitions.hex_f9.hex_6c.Def_TCS500_C_Word
-- name    : TCS500_C_Word
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:49.248361+00:00
-- url     : https://prove2.me/theorems/f96c687f-27cb-5e08-8faa-d9540d3e6947
-- title:
--   TCS500 · Word RAMs, graph encodings and real machines
-- statement:
--   Defines finite word-RAM instructions, their run time and memory accesses, graph inputs, real machines and continuous computations.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-6536, TCS-6538, TCS-6539, TCS-6577, TCS-6594, TCS-6596, TCS-6598, TCS-6599, TCS-6657, TCS-6658, TCS-6937, TCS-7179, TCS-7228, TCS-7263, TCS-7404, TCS-7479, TCS-7525.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Word.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/WordGraphs.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/RealMachines.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Continuous.lean

import Definitions.hex_fe.hex_80.Def_TCS500_C_Proofs
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupC/Word.lean -/
section
/-! Finite instruction and state semantics adapted from the TCS-0557 pilot in ThreeSum/Card.lean.
This version accepts arbitrary finite word arrays and charges one step per emitted word. -/
namespace Atlas500.GroupC
namespace WordRAM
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
  | readInput (dst addr : Nat)
  | wordWidth (dst : Nat)
  | random (dst : Nat)
  | emit (src : Nat)
  | halt (verdict : Bool)

abbrev Program := List Instr

/-- Local instruction policies are fixed by each card, independent of the input. -/
structure Policy where
  forbidZeroDiv : Bool := false
  shortShiftOnly : Bool := false
  hasRemainder : Bool := true
  bitCoins : Bool := false
  separateInput : Bool := false
  hasWidth : Bool := false

def integerPolicy : Policy := { forbidZeroDiv := true }
def matchingPolicy : Policy := { integerPolicy with separateInput := true, hasWidth := true }
def restrictedShift : Policy := { integerPolicy with shortShiftOnly := true }

structure State (w : Nat) where
  pc : Nat
  outRev : List (BitVec w)
  reg : Nat → BitVec w
  mem : BitVec w → BitVec w
  input : BitVec w → BitVec w := fun _ => 0
  policy : Policy := {}

inductive Action (w : Nat) where
  | halt (verdict : Bool)
  | go (next : State w)
  | draw (next : BitVec w → State w)

def step {w : Nat} (P : Program) (s : State w) : Action w :=
  let writeReg (i : Nat) (v : BitVec w) : State w :=
    { s with pc := s.pc + 1, reg := fun j => if j = i then v else s.reg j }
  let branch (condition : Bool) (label : Nat) : Action w :=
    .go { s with pc := if condition then label else s.pc + 1 }
  match P[s.pc]? with
  | none => .go s
  | some (.halt b) => .halt b
  | some (.emit j) => .go {s with pc := s.pc + 1, outRev := s.reg j :: s.outRev}
  | some (.lit d v) => .go (writeReg d (BitVec.ofNat w v))
  | some (.copy d i) => .go (writeReg d (s.reg i))
  | some (.invert d i) => .go (writeReg d (~~~(s.reg i)))
  | some (.binary op d i j) =>
      let illegal := match op with
        | .quot => s.policy.forbidZeroDiv && s.reg j == 0
        | .rem => !s.policy.hasRemainder || (s.policy.forbidZeroDiv && s.reg j == 0)
        | .shl | .shr => s.policy.shortShiftOnly && decide (w ≤ (s.reg j).toNat)
        | _ => false
      if illegal then .go s else .go (writeReg d (op.eval (s.reg i) (s.reg j)))
  | some (.readInput d i) =>
      if s.policy.separateInput then .go (writeReg d (s.input (s.reg i))) else .go s
  | some (.wordWidth d) =>
      if s.policy.hasWidth then .go (writeReg d (BitVec.ofNat w w)) else .go s
  | some (.load d i) => .go (writeReg d (s.mem (s.reg i)))
  | some (.store i j) =>
      .go { s with pc := s.pc + 1, mem := fun a => if a = s.reg i then s.reg j else s.mem a }
  | some (.jump l) => branch true l
  | some (.ifEq i j l) => branch (s.reg i == s.reg j) l
  | some (.ifLt i j l) => branch ((s.reg i).ult (s.reg j)) l
  | some (.random d) => .draw (fun u =>
      writeReg d (if s.policy.bitCoins then BitVec.ofNat w (u.toNat % 2) else u))

noncomputable section
def start (w : ℕ) (xs : List ℤ) : State w :=
  { pc := 0, outRev := [], reg := fun _ => 0, mem := fun i => BitVec.ofInt w (xs.getD i.toNat 0) }
def startWith (policy : Policy) (w : ℕ) (xs : List ℤ) : State w :=
  let initial := start w xs
  if policy.separateInput then { initial with mem := fun _ => 0, input := initial.mem, policy }
  else { initial with policy }
def funds (n : ℕ) (r : ℝ) := ⌈(n:ℝ)^r⌉₊
def width4 (n : ℕ) := ⌈4*log₂ (n+2)⌉₊
def clog (n : ℕ) := (n-1).log2+1

def run {w} (p : Program) : (t : ℕ) → (Fin t → Fin (2^w)) → State w → Option (Bool × List (BitVec w))
  | 0,_,_ => none
  | t+1,r,s => match step p s with
    | .halt b => some (b,s.outRev.reverse)
    | .go u => run p t (fun i => r i.succ) u
    | .draw f => run p t (fun i => r i.succ) (f (BitVec.ofNat w (r 0).val))
def runsWith (policy : Policy) (p : Program) (w t : ℕ) (x : List ℤ) (ok : Bool → List (BitVec w) → Prop) : Prop := by
  classical
  let good (r : Fin t → Fin (2^w)) := ∃ b y, run p t r (startWith policy w x) = some (b,y) ∧ ok b y
  exact (∀ r, (run p t r (startWith policy w x)).isSome) ∧
    2 * Fintype.card (Fin t → Fin (2^w)) ≤ 3 * (Finset.univ.filter good).card
def runs := runsWith {}
/-- A constant times a real-valued positive time bound permits exactly its integer floor. -/
def clock (C : ℕ) (base : ℕ) (exponent : ℝ) := ⌊(C:ℝ)*(base:ℝ)^exponent⌋₊
def yes (P : Prop) {w} (b : Bool) (_ : List (BitVec w)) := (b = true ↔ P)
def deterministic (p : Program) := ∀ i, Instr.random i ∉ p
def words {d} (w : ℕ) (x : Cube d) : List ℤ :=
  (List.range ((d+w-1)/w)).map fun j =>
    ((Finset.univ.filter (fun i : Fin d => i.val/w=j ∧ x i = true)).sum fun i => (2:ℤ)^(i.val%w))
def lists {n d} (w : ℕ) (A B : Fin n → Cube d) : List ℤ :=
  ([n,d] : List ℤ) ++ (List.ofFn fun i => words w (A i)).flatten ++ (List.ofFn fun i => words w (B i)).flatten

def TCS6596 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℕ, 1 ≤ c ∧
  ¬ ∃ (p : Program) (scale C : ℕ), 2 ≤ scale ∧ ∀ n : ℕ, 2 ≤ n →
    let d := ⌈c*log₂ n⌉₊; let w := scale*clog (n+d+2)
    ∀ A B : Fin n → Cube d, runs p w ((C+1)*funds n (2-ε)) (lists w A B)
      (yes (∃ i j, ∀ z, A i z = false ∨ B j z = false))

def TCS6599 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℕ, 1 ≤ c ∧
  ¬ ∃ (p : Program) (C : ℕ), ∀ n : ℕ, 2 ≤ n →
    let d := ⌈c*log₂ n⌉₊; let w := max (width4 n) (clog (2*n*d+n+d+8))
    ∀ A B : Fin n → Cube d, runs p w ((C+1)*funds n (2-ε)) (lists w A B)
      (yes (∃ i, ∀ j, ∃ z, A i z = true ∧ B j z = true))

def edit : List Bool → List Bool → Prop
  | x,y => ∃ a b : List Bool, ∃ v : Bool,
    (x = a++b ∧ y = a++v::b) ∨ (x = a++v::b ∧ y = a++b) ∨ (x = a++v::b ∧ y = a++(!v)::b)
def edits (x : List Bool) : ℕ → List Bool → Prop
  | 0,y => x=y
  | i+1,y => ∃ z, edits x i z ∧ edit z y
def TCS7179 : Prop := ∃ (ε : ℝ) (C : ℕ) (p : Program), 0 < ε ∧ ε ≤ 1 ∧ deterministic p ∧
  ∀ n, 1 ≤ n → ∀ x y : Cube n, let a := List.ofFn x; let b := List.ofFn y
  runsWith { restrictedShift with hasRemainder := false } p (width4 n) (clock (C+1) (n+1) (2-ε)) ((n:ℤ)::(a++b).map (fun v => (v.toNat:ℤ)))
    (fun _ z => z.map BitVec.toNat = [sInf {j | edits a j b}])

def TCS6598 : Prop := ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∀ a : ℕ, 1 ≤ a →
  ∃ (p : Program) (b C : ℕ), 1 ≤ b ∧
  (∀ n ≥ 2, let w := b*clog (n+2); 2*n^a < 2^(w-1) ∧ 2*n+1 ≤ 2^w) ∧
  ∀ n : ℕ, 2 ≤ n → ∀ A B : Fin n → ℤ,
    (∀ i, (A i).natAbs ≤ n^a ∧ (B i).natAbs ≤ n^a) →
    let w := b*clog (n+2)
    runsWith integerPolicy p w (clock (C+1) n (2-ε)) ((n:ℤ)::List.ofFn A ++ List.ofFn B)
      (fun _ z => z.map BitVec.toInt = List.ofFn (fun k : Fin (2*n-1) =>
        sInf {v : ℤ | ∃ i j : Fin n, i.val+j.val = k.val ∧ v = A i + B j}))

def TCS6594 : Prop := ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ d : ℕ, 1 ≤ d ∧
  ¬ ∃ (p : Program) (C r N₀ : ℕ), ∀ n : ℕ, 1 ≤ n → ∀ (F : List (Subsets n)) (k : ℕ),
    F.Nodup → (∀ S ∈ F, S.card ≤ d) → k ≤ n →
    let x : List ℤ := ([n,F.length,k] : List ℤ) ++ F.flatMap (fun S => (S.card:ℤ)::(S.sort (· ≤ ·)).map (fun i => ((i.val:ℤ)+1)))
    ∃ t : ℕ, (N₀ ≤ n → t ≤ ⌊(C+1:ℝ)*(2-ε)^n*(n+1)^r⌋₊) ∧
    runs p ⌈4*(n + log₂ (F.length+2)+1)⌉₊ t x
      (yes (∃ H : Finset (Subsets n), (∀ S ∈ H, S ∈ F) ∧ H.card ≤ k ∧ ∀ i : Fin n, ∃ S ∈ H, i ∈ S))

def csr {n} (rows : Fin n → List (Fin n)) (m : ℕ) : List ℤ :=
  let lens := List.ofFn fun i => (rows i).length
  ([n,m] : List ℤ) ++ (lens.scanl (·+·) 0).map Int.ofNat ++
    (List.ofFn fun i => (rows i).map (fun j => ((j.val:ℤ)+1))).flatten
def TCS6539 : Prop := ∃ p : Program, ∀ ε : ℝ, 0 < ε → ∃ S₀ : ℕ, ∀ n (G : Graph n),
  ∀ rows : Fin n → List (Fin n), (∀ i, (rows i).Nodup ∧ ∀ j, j ∈ rows i ↔ G.Adj i j) →
  let m := (List.ofFn fun i => (rows i).length).sum/2
  let S := n+m+2
  ∃ t : ℕ, (S₀ ≤ S → t ≤ clock 1 S (1+ε)) ∧
    runsWith integerPolicy p (width4 n) t (csr rows m) (yes (cyclic G.Adj 3))

end
end WordRAM
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/WordGraphs.lean -/
section
namespace Atlas500.GroupC
open WordRAM
noncomputable section

def edgeList {n m : ℕ} (E : Fin m → Arc n) :=
  ([n,m]:List ℤ) ++ (List.ofFn fun i => [(E i).1.val,(E i).2.val]).flatten.map Int.ofNat
def publicEdges {n m : ℕ} (E : Fin m → Arc n) : List ℤ :=
  (List.ofFn fun i => ([(E i).1.val+1,(E i).2.val+1] : List ℤ)).flatten
def validEdges {n m} (E : Fin m → Arc n) := Function.Injective E ∧ ∀ i, (E i).1 < (E i).2
def isMatching {n m} (E : Fin m → Arc n) (S : Subsets m) :=
  ∀ i : Fin n, (S.filter (fun j => (E j).1=i ∨ (E j).2=i)).card ≤ 1
def outputSet {m w} (z : List (BitVec w)) (S : Subsets m) := ∃ L : List (Fin m),
  L.Nodup ∧ L.toFinset = S ∧ z.map BitVec.toNat = L.length::L.map (fun j => j.val+1)
def mass (policy : Policy) (p : Program) (w : ℕ) (x : List ℤ) (t : ℕ) (good : List (BitVec w) → Prop) := by
  classical exact ((Finset.univ.filter (fun r : Fin t → Fin (2^w) =>
    ∃ b y, run p t r (startWith policy w x)=some (b,y) ∧ good y)).card:ℝ)/Fintype.card (Fin t → Fin (2^w))
def meanBound (policy : Policy) (p : Program) (w : ℕ) (x : List ℤ) (B : ℝ) :=
  ∀ t : ℕ, (∑ j ∈ Finset.range t, (1-mass policy p w x j (fun _ => True))) ≤ B
def allReturns (policy : Policy) (p : Program) (w : ℕ) (x : List ℤ) (ok : List (BitVec w) → Prop) :=
  ∀ t r b y, run p t r (startWith policy w x)=some (b,y) → ok y
def prob (policy : Policy) (p : Program) (w : ℕ) (x : List ℤ) (good : List (BitVec w) → Prop) :=
  sSup (Set.range (fun t => mass policy p w x t good))

def TCS6538 : Prop := ∃ (p : Program) (b : ℕ), 2 ≤ b ∧ ∀ ε : ℝ, 0 < ε →
  ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n m (E : Fin m → Arc n), validEdges E →
  let N := n+m+2; let w := b*clog N
  let x := ([n,m] : List ℤ) ++ (List.range n).map (fun i => (i:ℤ)+1) ++ publicEdges E
  prob matchingPolicy p w x (fun _ => True) = 1 ∧
  (N₀ ≤ N → meanBound matchingPolicy p w x (C*(N:ℝ)^(1+ε))) ∧
  allReturns matchingPolicy p w x (fun z => ∃ S, outputSet z S ∧ isMatching E S) ∧
    2/3 ≤ prob matchingPolicy p w x (fun z => ∃ S, outputSet z S ∧ isMatching E S ∧
      ∀ T, isMatching E T → T.card ≤ S.card)

def edgeKey {n : ℕ} (a b : Fin n) : Arc n := (min a b,max a b)
def spanning {n} (G : Graph n) (S : Finset (Arc n)) :=
  S.card=n-1 ∧ (∀ e ∈ S, e.1 < e.2 ∧ G.Adj e.1 e.2) ∧
  ∀ i j, Relation.ReflTransGen (fun a b => edgeKey a b ∈ S) i j
def printTree {n w} (S : Finset (Arc n)) (z : List (BitVec w)) := ∃ L : List (Arc n),
  (L.map fun e => edgeKey e.1 e.2).Nodup ∧ (L.map fun e => edgeKey e.1 e.2).toFinset=S ∧
  z.map BitVec.toNat=L.flatMap (fun e => [e.1.val+1,e.2.val+1])
def TCS7404 : Prop := by
  classical exact ∃ (p : Program) (B C : ℕ), 2 ≤ B ∧ ∀ n (G : Graph n), 1 ≤ n → G.Connected →
    ∀ V : Fin n → List (Fin n), (∀ i, (V i).Nodup ∧ ∀ j, j ∈ V i ↔ G.Adj i j) →
    let m := (List.ofFn fun i => (V i).length).sum/2; let x := csr V m; let w := B*clog (n+2)
    (prob integerPolicy p w x (fun _ => True) = 1) ∧
    meanBound integerPolicy p w x ((C+1)*(m+1):ℕ) ∧ allReturns integerPolicy p w x (fun z => ∃ S, spanning G S ∧ printTree S z) ∧
    ∀ S, spanning G S → prob integerPolicy p w x (printTree S) = 1/((Finset.univ.filter (spanning G)).card:ℝ)

def net {n m} (E : Fin m → Arc n) (f : Fin m → ℕ) (i : Fin n) : ℤ :=
  (∑ j, if (E j).1=i then (f j:ℤ) else 0) - (∑ j, if (E j).2=i then (f j:ℤ) else 0)
def flow {n m} (E : Fin m → Arc n) (c : Fin m → ℕ) (s t : Fin n) (f : Fin m → ℕ) :=
  (∀ i, f i ≤ c i) ∧ ∀ i, i ≠ s → i ≠ t → net E f i=0
def TCS7228 : Prop := ∀ a : ℕ, 1 ≤ a → ∃ (p : Program) (B k C : ℕ), a+3 ≤ B ∧
  ∀ n m (E : Fin m → Arc n) (s t : Fin n) (cap : Fin m → ℕ), 2 ≤ n → s ≠ t →
  Function.Injective E → (∀ i, (E i).1 ≠ (E i).2 ∧ cap i ≤ n^a) →
  let x : List ℤ := ([n,m,s.val+1,t.val+1]:List ℤ) ++ (List.range n).map (fun i => ((i:ℤ)+1))
  let xs := x ++ (List.ofFn fun j => ([(E j).1.val+1,(E j).2.val+1,cap j]:List ℤ)).flatten
  runsWith { integerPolicy with hasRemainder := false } p (B*clog (n+2)) ((C+1)*(m+n)*(clog (n+2))^k) xs (fun _ out =>
    ∃ f, out.map BitVec.toNat=List.ofFn f ∧ flow E cap s t f ∧ ∀ g, flow E cap s t g → net E g s ≤ net E f s)

def cycleEdges {n} (L : List (Fin n)) :=
  (L.zip (L.drop 1 ++ L.take 1)).map (fun (u,v) => edgeKey u v)
def TCS7525 : Prop := ∃ (p : Program) (C a b c q : ℕ), 1 ≤ C ∧ 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 2 ≤ q ∧
  ∀ n m (E : Fin m → Arc n), 1 ≤ n → validEdges E →
  let h := clog (n+2)
  runsWith { restrictedShift with bitCoins := true } p (q*h) (C*(n+m)*h^a) (([n,m]:List ℤ) ++ publicEdges E) (fun _ z =>
    ∃ (cycles : List (List (Fin n))) (R : List (Fin m)), R.length ≤ C*n*h^c ∧
      (∀ L ∈ cycles, L.Nodup ∧ 3 ≤ L.length ∧ L.length ≤ C*h^b) ∧
      ((R.map E) ++ cycles.flatMap cycleEdges).Perm (List.ofFn E) ∧
      z.map BitVec.toNat = cycles.length::cycles.flatMap (fun L => L.length::L.map (fun i => i.val+1)) ++ R.length::R.map Fin.val)

def pathWeight {n} (E : Fin n → Fin n → Option ℤ) : Fin n → Fin n → ℤ → Prop :=
  fun i j w => Relation.ReflTransGen (fun a b : Fin n × ℤ => ∃ c, E a.1 b.1=some c ∧ b.2=a.2+c) (i,0) (j,w)
def apspWords {n} (A : Fin n → Fin n → Option ℤ) :=
  (List.ofFn fun i => (List.ofFn fun j => match A i j with
    | none => ([0,0]:List ℤ) | some z => [1,z]).flatten).flatten
def TCS6937 : Prop := ∀ ε : ℚ, 0 < ε → ε ≤ 1 → ∃ c : ℕ, 1 ≤ c ∧
  ¬∃ (p : Program) (a C : ℕ), c+4 ≤ a ∧ ∀ n, 2 ≤ n → ∀ E : Fin n → Fin n → Option ℤ,
    (∀ i j z, E i j=some z → z.natAbs ≤ n^c) → (∀ i z, pathWeight E i i z → 0 ≤ z) →
    let w := ⌈a*log₂ (n+1)⌉₊
    runsWith { integerPolicy with bitCoins := true } p w (clock (C+1) n (3-(ε:ℝ))) ((n:ℤ)::apspWords E) (fun _ z =>
      ∃ D : Fin n → Fin n → Option ℤ, z=(apspWords D).map (BitVec.ofInt w) ∧
        ∀ i j, match D i j with
        | none => ¬∃ a, pathWeight E i j a
        | some d => pathWeight E i j d ∧ ∀ e, pathWeight E i j e → d ≤ e)
end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/RealMachines.lean -/
section
namespace Atlas500.GroupC
noncomputable section
inductive RealMode | compare | additive | field deriving DecidableEq
inductive RealInstr where
  | basic (i : WordRAM.Instr)
  | realConst (dst : ℕ) (v : ℚ)
  | read (dst addr : ℕ) | store (addr src : ℕ) | copy (dst src : ℕ)
  | less (a b pc : ℕ) | arith (dst a b : ℕ) (op : Fin 4)
  | coin (dst : ℕ) | emitReal (src : ℕ) | emitInfinity
def permitted (mode : RealMode) (random : Bool) : RealInstr → Prop
  | .basic (.random _) => False
  | .coin _ => random=true
  | .realConst .. | .emitReal .. | .emitInfinity => mode ≠ .compare
  | .arith _ _ _ op => mode=.field ∨ mode=.additive ∧ op.val < 2
  | _ => True

structure RealState (w : ℕ) where
  ctl : WordRAM.State w
  regs : ℕ → ℝ
  mem : BitVec w → ℝ
  out : List (Option ℝ)
def realStart (w : ℕ) (words : List ℤ) (keys : List ℝ) : RealState w :=
  ⟨WordRAM.start w words,fun _ => keys.getD 0 0,fun i => keys.getD i.toNat (keys.getD 0 0),[]⟩
abbrev RealProgram := List RealInstr
def realRun {w} (P : RealProgram) : (t : ℕ) → Cube t → RealState w → Option (List (BitVec w) × List (Option ℝ))
  | 0,_,_ => none
  | t+1,r,s => Id.run do
    let c := s.ctl; let nxt := {c with pc:=c.pc+1}
    let cont (v : RealState w) := realRun P t (fun i => r i.succ) v
    let wr (i : ℕ) (x : ℝ) := cont {s with ctl:=nxt, regs:=Function.update s.regs i x}
    match P[c.pc]? with
    | none => return none
    | some (.basic _) =>
      let Q := P.map (fun op => match op with | .basic i => i | _ => WordRAM.Instr.jump 0)
      match WordRAM.step Q c with
      | .halt _ => return some (c.outRev.reverse,s.out.reverse)
      | .go c' => return cont {s with ctl:=c'}
      | .draw _ => return none
    | some (.coin dst) => return cont {s with ctl:={nxt with reg:=Function.update c.reg dst (BitVec.ofNat w (r 0).toNat)}}
    | some (.realConst dst v) => return wr dst v
    | some (.read dst addr) => return wr dst (s.mem (c.reg addr))
    | some (.store addr src) => return cont {s with ctl:=nxt,mem:=Function.update s.mem (c.reg addr) (s.regs src)}
    | some (.copy dst src) => return wr dst (s.regs src)
    | some (.less a b pc) => return cont {s with ctl:={c with pc:=if s.regs a<s.regs b then pc else c.pc+1}}
    | some (.arith dst a b op) =>
      let x := s.regs a; let y := s.regs b
      if op.val=3 ∧ y=0 then return none
      return wr dst (match op.val with | 0 => x+y | 1 => x-y | 2 => x*y | _ => x/y)
    | some (.emitReal src) => return cont {s with ctl:=nxt,out:=some (s.regs src)::s.out}
    | some .emitInfinity => return cont {s with ctl:=nxt,out:=none::s.out}

def connects {n m} (E : Fin m → Arc n) (S : Subsets m) := ∀ i j : Fin n,
  Relation.ReflTransGen (fun a b => ∃ s ∈ S, E s=(a,b) ∨ E s=(b,a)) i j
def TCS6536 : Prop := ∃ (B C : ℕ) (p : RealProgram), 2 ≤ B ∧ (∀ i ∈ p, permitted .compare false i) ∧
  ∀ n m (E : Fin m → Arc n) (d : Fin m → ℝ), 1 ≤ n → validEdges E → connects E Finset.univ →
  let N := n+m+2; let w := B*WordRAM.clog N
  ∃ (idx : List (Fin m)) (out : List (BitVec w)), realRun p ((C+1)*(n+m)) (fun _ => false)
      (realStart w (edgeList E) (List.ofFn d)) = some (out,[]) ∧
    out.map BitVec.toNat = idx.map Fin.val ∧ idx.length=n-1 ∧ idx.Nodup ∧ connects E idx.toFinset ∧
    ∀ T : Subsets m, T.card=n-1 → connects E T → (∑ j ∈ idx.toFinset, d j) ≤ ∑ j ∈ T, d j

def TCS7263 : Prop := ∃ (B C : ℕ) (p : RealProgram), 3 ≤ B ∧ (∀ i ∈ p, permitted .additive false i) ∧
  ∀ n m (E : Fin m → Arc n) (d : Fin m → ℝ) (s : Fin n), 2 ≤ n →
  Function.Injective E → (∀ i, (E i).1 ≠ (E i).2 ∧ 0 ≤ d i) →
  let w := B*WordRAM.clog (n+2)
  let path (j : Fin n) (cost : ℝ) := Relation.ReflTransGen (fun a b : Fin n × ℝ =>
    ∃ i, E i=(a.1,b.1) ∧ b.2=a.2+d i) (s,0) (j,cost)
  ∃ D : Fin n → Option ℝ, realRun p ((C+1)*(n+m)) (fun _ => false)
      (realStart w ((s.val:ℤ)::edgeList E) (List.ofFn d)) = some ([],List.ofFn D) ∧
    ∀ i, match D i with
      | none => ¬∃ v, path i v
      | some d => path i d ∧ ∀ v, path i v → d ≤ v
end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Continuous.lean -/
section
namespace Atlas500.GroupC
open AtlasA MeasureTheory ProbabilityTheory
noncomputable section

def unitLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)
def independentLaw {A : Type} [Fintype A] (μ : Measure ℝ) : Measure (A → ℝ) := Measure.pi (fun _ => μ)
def flipGain {n m} (E : Fin m → Arc n) (w : Fin m → ℝ) (S : Subsets n) : ℝ :=
  ∑ i, if (E i).1 ∈ S ↔ (E i).2 ∉ S then w i else 0
def flipLength {n m} (E : Fin m → Arc n) (w : Fin m → ℝ) := sSup {t : ℕ |
  ∃ S : Fin (t+1) → Subsets n, ∀ i : Fin t,
    ∃ u : Fin n, (∀ v, (v ∈ S i.succ ↔ if v=u then v ∉ S i.castSucc else v ∈ S i.castSucc)) ∧
      flipGain E w (S i.castSucc) < flipGain E w (S i.succ)}
def TCS6658 : Prop := ∃ C a b : ℕ, ∀ n m (E : Fin m → Arc n), 1 ≤ n → validEdges E →
  ∀ (φ : ℝ) (f : Fin m → ℝ → ℝ), 1/2 ≤ φ →
  (∀ i, Measurable (f i) ∧ (∀ x, 0 ≤ f i x ∧ f i x ≤ φ ∧ (x ∉ Set.Icc (-1) 1 → f i x=0)) ∧
    (∫ x, f i x) = 1) →
  (∫ w, (flipLength E w:ℝ) ∂Measure.pi (fun i => volume.withDensity (fun x => ENNReal.ofReal (f i x)))) ≤
    (C+1)*(n+1)^a*(1+φ)^b

def maxValue {n} (x : Fin n → ℝ) := (List.ofFn x).foldl max 0
abbrev Stopper (n : ℕ) := (j : ℕ) → (Fin j → Fin n) → (Fin j → ℝ) → ℝ → Bool
def pay {n} (A : Stopper n) (x : Fin n → ℝ) (π : Equiv.Perm (Fin n)) (u : ℝ) :=
  let stops (i : Fin n) := A (i.val+1) (fun z => π ⟨z.val,by omega⟩)
    (fun z => x (π ⟨z.val,by omega⟩)) u
  match (List.finRange n).find? stops with | none => 0 | some i => x (π i)
def prophetGood (r : ℝ) := ∀ n : ℕ, 1 ≤ n → ∀ μ : Fin n → Measure ℝ,
  (∀ i, IsProbabilityMeasure (μ i) ∧ (μ i) (Set.Iio 0)=0) →
  Integrable (maxValue (n:=n)) (Measure.pi μ) → 0 < ∫ x, maxValue x ∂Measure.pi μ →
  ∀ ε : ℝ, 0 < ε → ∃ A : Stopper n,
    (∀ j ids, Measurable (fun v : (Fin j → ℝ) × ℝ => A j ids v.1 v.2)) ∧
    (r-ε)*(∫ x, maxValue x ∂Measure.pi μ) ≤ permAvg (fun π =>
      ∫ x, ∫ u, pay A x π u ∂unitLaw ∂Measure.pi μ)
def TCS7479 (a : ℝ) : Prop := |a-sSup {r : ℝ | prophetGood r}| ≤ 1/100

def normV {n} (v : Fin n → ℝ) := Real.sqrt (∑ i, (v i)^2)
def commonNum (b : ℕ) (x : ℝ) : ℤ := ⌊(2:ℝ)^b * max (-(2:ℝ)^b) (min x ((2:ℝ)^b))⌋
def tensorInput {k n} (ε : ℚ) (v : Fin n → ℝ) (Z : (Fin k → Fin n) → ℝ) :=
  let b := ⌈10*k*log₂ n⌉₊
  let tuples := (List.finRange n).map id
  let rows := List.ofFn (fun i : Fin k => i)
  let idx := rows.foldr (fun _ xs => tuples.flatMap (fun a => xs.map (a::·))) [[]]
  codeNat n ++ idx.flatMap (fun f => if h : f.length=k then
    let j (i : Fin k) := f[i.val]'(by omega)
    intBits (commonNum b ((n:ℝ)^((k:ℝ)/4-ε) * (∏ i, v (j i)) + Z j)) else [])
def TCS6657 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ ε c : ℚ, 0 < ε → ε < (k-2:ℕ)/4 → 0 < c → c < 1 →
  ¬∃ (M : TM) (a b N : ℕ), ∀ n ≥ max N 2,
    let t := poly a b n
    let success (g : Fin n → ℝ) (Z : (Fin k → Fin n) → ℝ) :=
      let v (i : Fin n) := g i / normV g
      chance M (tensorInput ε v Z) t (fun r => ∃ w : Fin n → ℚ,
        r.output = listCode ratBits (List.ofFn w) ∧ 0 < normV (fun i => w i) ∧
        (c:ℝ)*normV (fun i => w i) ≤ |∑ i, (w i:ℝ)*v i|)
    (∀ v Z, everyRun M (tensorInput (k:=k) (n:=n) ε v Z) t (fun _ => True)) ∧
    (2/3:ℝ) ≤ ∫ g, ∫ Z, success g Z ∂independentLaw (gaussianReal 0 1) ∂independentLaw (gaussianReal 0 1)

def fieldChance (p : RealProgram) (w : ℕ) (x : List ℤ) (z : List ℝ) (t : ℕ) (ok : List ℕ → Prop) : ℝ := by
  classical exact avg (fun r : Cube t => if ∃ o, realRun p t r (realStart w x z)=some (o,[]) ∧ ok (o.map BitVec.toNat) then 1 else 0)
def permList {n} (p : Equiv.Perm (Fin n)) := List.ofFn fun i => (p i).val
def TCS7378 : Prop := ∃ (p : RealProgram) (B a b : ℕ) (η : ℕ → ℝ),
  (∀ i ∈ p, permitted .field true i) ∧ (∀ n, 0 ≤ η n) ∧ (∀ ζ : ℝ, 0 < ζ → ∃ N, ∀ n ≥ N, η n < ζ) ∧
  let experiment (n t : ℕ) (z : (Fin n × Fin n × Fin n) → ℝ) (ok : List ℕ → Prop) :=
    fieldChance p ((B+1)*WordRAM.clog (n+2)) [n] ((List.ofFn fun i => (List.ofFn fun j =>
      (List.ofFn fun k => z (i,j,k))).flatten).flatten) t ok
  (∀ n ≥ 1, ∀ z, (∀ e, 0 ≤ z e) → experiment n (poly a b n) z (fun o =>
    ∃ u v : Equiv.Perm (Fin n), o=permList u++permList v) = 1) ∧
  ∀ ζ : ℝ, 0 < ζ → ∃ N, ∀ n ≥ max N 1, (1-ζ) ≤ ∫ z,
    experiment n (poly a b n) z (fun o => ∃ u v : Equiv.Perm (Fin n), o=permList u++permList v ∧
      ∀ h j : Equiv.Perm (Fin n), (∑ i, z (i,u i,v i)) ≤ (1+η n)*(∑ i, z (i,h i,j i)))
    ∂independentLaw (volume.withDensity (fun x => if 0 ≤ x then ENNReal.ofReal (Real.exp (-x)) else 0))

def TCS7379 : Prop := ∃ (p : RealProgram) (B a b : ℕ), (∀ i ∈ p, permitted .field true i) ∧
  ∀ (n : ℕ) (hn : 2 ≤ n),
  let good (d : (Fin n × Fin n) → ℝ) (o : List ℕ) := ∃ u : Equiv.Perm (Fin n), o=permList u ∧
    ∀ v, tourCost (by omega : 0<n) (fun i j => d (i,j)) u ≤ tourCost (by omega : 0<n) (fun i j => d (i,j)) v
  let sample (d : (Fin n × Fin n) → ℝ) (t : ℕ) (ok : List ℕ → Prop) :=
    fieldChance p ((B+1)*WordRAM.clog (n+2)) [n] ((List.ofFn fun i =>
      (List.ofFn fun j => if i=j then 0 else d (i,j))).flatten) t ok
  (∀ (d : (Fin n × Fin n) → ℝ) (t : ℕ) (r : Cube t) (out : List (BitVec ((B+1)*WordRAM.clog (n+2))) × List (Option ℝ)),
    let start := realStart ((B+1)*WordRAM.clog (n+2)) [n] ((List.ofFn fun i =>
      (List.ofFn fun j => if i=j then 0 else d (i,j))).flatten)
    realRun p t r start = some out → out.2 = [] ∧ good d (out.1.map BitVec.toNat)) ∧
  (∀ ζ : ℝ, 0 < ζ → ∃ t, 1-ζ ≤ ∫ d, sample d t (good d) ∂independentLaw unitLaw) ∧
  (∀ ζ : ℝ, 0 < ζ → ∃ N : ℕ, ∀ m ≥ max 2 N, 1-ζ ≤
   ∫ d : (Fin m × Fin m) → ℝ, fieldChance p ((B+1)*WordRAM.clog (m+2)) [m]
      ((List.ofFn fun i => (List.ofFn fun j => if i=j then 0 else d (i,j))).flatten) (poly a b m)
      (fun _ => True) ∂independentLaw unitLaw)

abbrev Position (d : ℕ) := Fin d → ℝ
abbrev History (d T : ℕ) := Fin T → Position d × ℝ
abbrev Policy (d T : ℕ) := Fin T → History d T → Measure (Position d)
def normalized {d} (K : Set (Position d)) := body K ∧
  (∀ x, normV x ≤ 1 → x ∈ K) ∧ ∀ x ∈ K, normV x ≤ d
def lossOn {d} (K : Set (Position d)) (f : Position d → ℝ) := Measurable f ∧
  (∀ x ∈ K, 0 ≤ f x ∧ f x ≤ 1) ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
    f (fun i => a*x i+(1-a)*y i) ≤ a*f x+(1-a)*f y
def played {d T} (A : Policy d T) (f : Fin T → Position d → ℝ) :
    List (Fin T) → History d T → ℝ
  | [],_ => 0
  | j::js,h => ∫ x, f j x + played A f js (Function.update h j (x,f j x)) ∂(A j h)
def TCS6577 : Prop := ∃ (C : ℝ) (a : ℕ), 0 < C ∧ ∀ d T : ℕ, 1 ≤ d → 1 ≤ T →
  ∀ K : Set (Position d), normalized K → ∀ ε : ℝ, 0 < ε → ∃ A : Policy d T,
  (∀ j h, IsProbabilityMeasure (A j h) ∧ (A j h) Kᶜ=0) ∧
  (∀ j E, MeasurableSet E → Measurable (fun h => (A j h) E)) ∧
  ∀ f : Fin T → Position d → ℝ, (∀ j, lossOn K (f j)) →
    ∀ y ∈ K, played A f (List.finRange T) (fun _ => (fun _ => 0,0)) - (∑ j, f j y)
      ≤ C*d*Real.sqrt T*(log₂ (d+T+2))^a + ε
end
end Atlas500.GroupC
end


/-- The TCS-7179 predicate from this collection of definitions. -/
noncomputable def TCS500_C_Word := @Atlas500.GroupC.WordRAM.TCS7179


