-- Prove2me | Definitions.hex_ec.hex_7f.Def_TCS500_A_Automata
-- name    : TCS500_A_Automata
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:19.930822+00:00
-- url     : https://prove2.me/theorems/ec7fdfaa-8149-541f-bc54-133354cc6675
-- title:
--   TCS500 · Automata, logic, graphs and uniform reductions
-- statement:
--   Defines finite automata and languages, logic and graph predicates, and the resource bounds and reductions used in uniform computational models.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0128, TCS-0154, TCS-0163, TCS-0164, TCS-0167, TCS-1992, TCS-3263, TCS-4245, TCS-5773, TCS-5904, TCS-5969, TCS-6504, TCS-6559, TCS-6560, TCS-6561, TCS-6562, TCS-6565, TCS-6567, TCS-6568, TCS-6643, TCS-6644, TCS-6785, TCS-7172, TCS-7230, TCS-7232, TCS-7259, TCS-7363, TCS-7380, TCS-7406, TCS-7408, TCS-7409, TCS-7410, TCS-7432, TCS-7532.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Automata.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Logic.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Graphs.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Uniform.lean

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations
import Mathlib.Tactic.Linarith

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupA/Automata.lean -/
section
namespace AtlasA
abbrev Word (a : Nat) := List (Fin a)
abbrev Language (a : Nat) := Word a → Prop
def wordCode {a} (w : Word a) := tuple (w.map fun x => bin x.val)
def natListCode (w : List Nat) := tuple (w.map bin)
structure DFA (a n : Nat) where
  initial : Fin n
  step : Fin n → Fin a → Fin n
  final : Fin n → Bool
def DFA.accepts {a n} (D : DFA a n) (w : Word a) := D.final (w.foldl D.step D.initial) = true
def DFA.code {a n} (D : DFA a n) := codeNat a ++ codeNat n ++ codeNat D.initial.val ++
  (List.ofFn fun q => (List.ofFn fun s => codeNat (D.step q s).val).flatten).flatten ++ List.ofFn D.final

def TCS0154 := ∃ C : Nat, ∀ (n : Nat), 1≤n → ∀ u v : Word 2, u.length=n → v.length=n → u≠v →
  ∃ (m : Nat) (D : DFA 2 m), m ≤ C*logSize n ∧ ¬ (D.accepts u ↔ D.accepts v)

inductive GReg (a : Nat)
  | empty | eps | letter (x : Fin a) | union (e f : GReg a) | cat (e f : GReg a)
  | neg (e : GReg a) | star (e : GReg a)
def GReg.lang {a} : GReg a → Language a
  | .empty => fun _ => False | .eps => fun w => w=[] | .letter x => fun w => w=[x]
  | .union e f => fun w => e.lang w ∨ f.lang w
  | .cat e f => fun w => ∃ u v, w=u++v ∧ e.lang u ∧ f.lang v
  | .neg e => fun w => ¬ e.lang w
  | .star e => fun w => ∃ parts : List (Word a), w=parts.flatten ∧ ∀ p ∈ parts, e.lang p
def GReg.depth {a} : GReg a → Nat
  | .empty | .eps | .letter _ => 0 | .union e f | .cat e f => max e.depth f.depth
  | .neg e => e.depth | .star e => e.depth+1
def TCS6559 := ∃ (a n : Nat) (D : DFA a n), 0<a ∧ ∀ e : GReg a, (∀ w, D.accepts w ↔ e.lang w) → 2≤e.depth

def concatLang {a} (xs : List (Language a)) (w : Word a) :=
  ∃ parts : List (Word a), List.Forall₂ (fun L u => L u) xs parts ∧ parts.flatten=w
def marked {a} (first : Language a) (tail : List (Fin a × Language a)) :=
  concatLang (first :: tail.flatMap fun (c,L) => [fun w => w=[c], L])
inductive BoolClose {a} (C : Language a → Prop) : Language a → Prop
  | base {L} : C L → BoolClose C L
  | neg {L} : BoolClose C L → BoolClose C (fun w => ¬ L w)
  | disj {L K} : BoolClose C L → BoolClose C K → BoolClose C (fun w => L w ∨ K w)
def dotDepth {a} : Nat → Language a → Prop
  | 0, L => L = (fun _ => False) ∨ L = (fun w => w=[]) ∨ L = (fun w => w≠[]) ∨ L = (fun _ => True)
  | k+1, L => BoolClose (fun K => ∃ ps : List (Language a × List (Fin a × Language a)),
      (∀ p ∈ ps, dotDepth k p.1 ∧ ∀ e ∈ p.2, dotDepth k e.2) ∧ K = fun w => ∃ p ∈ ps, marked p.1 p.2 w) L
def TCS6561 := ∀ k, Recursive fun x => ∃ (a n : Nat) (D : DFA a n), 0<a ∧ x=D.code ∧ dotDepth k D.accepts

inductive Mark (a : Nat) | left | char (x : Fin a) | right deriving DecidableEq
def onTape {a} (w : Word a) (p : Nat) : Mark a :=
  if p=0 then .left else match w[p-1]? with | none => .right | some c => .char c
structure Heads (a n h : Nat) where
  start : Fin n
  final : Fin n → Bool
  table : Fin n → (Fin h → Mark a) → Fin n → (Fin h → Motion) → Prop
def Heads.det {a n h} (A : Heads a n h) := ∀ q chars u v i j,
  A.table q chars u i → A.table q chars v j → u=v ∧ i=j
abbrev HeadConf (n h : Nat) := Fin n × (Fin h → Nat)
def Heads.next {a n h} (A : Heads a n h) (w : Word a) (s t : HeadConf n h) :=
  ∃ d, A.table s.1 (fun i => onTape w (s.2 i)) t.1 d ∧
    ∀ i, ((t.2 i : Nat) : Int) = shift (s.2 i) (d i) ∧ t.2 i≤w.length+1
def Heads.lang {a n h} (A : Heads a n h) (start : Nat) (requireStuck : Bool) (w : Word a) :=
  let step := fun s t => (requireStuck=true ∨ A.final s.1=false) ∧ A.next w s t
  ∃ t, Relation.ReflTransGen step (A.start, fun _ => start) t ∧ A.final t.1=true ∧
    (requireStuck=true → ¬ ∃ u, A.next w t u)
def TCS6560 := ∃ C k : Nat, 1≤C ∧ 1≤k ∧ ∀ (a n : Nat) (A : Heads a n 1), 0<a →
  ∃ (m : Nat) (D : Heads a m 1), D.det ∧ m≤C*(n+1)^k ∧ ∀ w, A.lang 0 false w ↔ D.lang 0 false w
def TCS7410 := ∃ (a n : Nat) (A : Heads a n 2), 0<a ∧ ∀ (m : Nat) (D : Heads a m 2),
  D.det → ¬ (∀ w, A.lang 1 true w ↔ D.lang 1 true w)

abbrev Sym (a r : Nat) := Fin a ⊕ Fin r
abbrev Pattern (a r : Nat) := List (Sym a r)
def scode {a r} : Sym a r → Nat | .inl i => i.val+1 | .inr j => a+j.val+1
def subst {a r} (σ : Fin r → Word a) (p : Pattern a r) := p.flatMap fun s => s.elim (fun c => [c]) σ
def patternCode {a r} (p : Pattern a r) := natListCode (p.map scode)
structure CFG (a r : Nat) where
  start : Fin r
  rules : List (Fin r × Pattern a r)
inductive Tree (a : Nat) where | leaf (x : Fin a) | node (v : Nat) (kids : List (Tree a))
def fitsCFG {a r} (G : CFG a r) : Sym a r → Tree a → Word a → Prop
  | .inl c, t, w => t=.leaf c ∧ w=[c]
  | .inr i, .node v kids, w => i.val=v ∧ ∃ (rhs : Pattern a r) (parts : List (Word a)), (i,rhs) ∈ G.rules ∧
    w=parts.flatten ∧ parts.length=kids.length ∧ rhs.length=kids.length ∧
    ∀ (j : Nat) (hj : j<kids.length), ∃ s u, rhs[j]?=some s ∧ parts[j]?=some u ∧ fitsCFG G s (kids[j]) u
  | .inr _, .leaf _, _ => False
termination_by _ t _ => sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem (List.getElem_mem hj); simp_wf; omega
def CFG.lang {a r} (G : CFG a r) (w : Word a) := ∃ t, fitsCFG G (.inr G.start) t w
def CFG.unamb {a r} (G : CFG a r) := ∀ w t u, fitsCFG G (.inr G.start) t w → fitsCFG G (.inr G.start) u w → t=u
def CFG.code {a r} (G : CFG a r) := codeNat a ++ codeNat r ++ codeNat G.start.val ++
  tuple (G.rules.map fun (v,p) => codeNat v.val ++ patternCode p)
def TCS0164 := ∃ L, Recursive L ∧ ∀ (a r s : Nat) (G : CFG a r) (H : CFG a s),
  G.unamb → H.unamb → (L (pair G.code H.code) ↔ ∀ w, G.lang w ↔ H.lang w)
def primitive {a} (w : Word a) := w≠[] ∧ ¬ ∃ (u : Word a) (k : Nat), u≠[] ∧ 2≤k ∧ (List.replicate k u).flatten=w
def TCS0167 := ∀ (a r : Nat) (G : CFG a r), 2≤a → ¬ ∀ w, G.lang w ↔ primitive w

structure ConjGram (a r : Nat) where
  start : Fin r
  rules : List (Fin r × List (Pattern a r))
  valid : ∀ p ∈ rules, p.2≠[]
def ConjGram.approx {a r} (G : ConjGram a r) : Nat → Fin r → Language a
  | 0, _, _ => False
  | d+1, i, w => ∃ ps, (i,ps) ∈ G.rules ∧ ∀ p ∈ ps, concatLang
      (p.map fun s => s.elim (fun c u => u=[c]) (G.approx d)) w
def ConjGram.lang {a r} (G : ConjGram a r) (w : Word a) := ∃ d, G.approx d G.start w
def TCS7406 := ∀ (a r : Nat) (G : ConjGram a r), ∃ (s : Nat) (H : ConjGram a s), ∀ w, H.lang w ↔ ¬ G.lang w

def ca {a r} (f : (Fin (2*r+1) → Fin a) → Fin a) (x : Int → Fin a) (i : Int) :=
  f fun j => x (i-r+j.val)
def TCS7409 := ∀ (a r : Nat) (f : (Fin (2*r+1) → Fin a) → Fin a), 0<a → Function.Surjective (ca f) →
  ∀ w : Word a, ∃ (x : Int → Fin a) (p : Nat), 0<p ∧ (ca f)^[p] x=x ∧ ∀ i : Fin w.length, x i.val=w[i]

structure NFA (a n : Nat) where
  start : Fin n → Bool
  finish : Fin n → Bool
  step : Fin n → Fin a → Fin n → Bool
def NFA.run {a n} (A : NFA a n) (w : Word a) (p : Fin (w.length+1) → Fin n) :=
  A.start (p 0)=true ∧ A.finish (p (Fin.last _))=true ∧ ∀ i : Fin w.length, A.step (p i.castSucc) w[i] (p i.succ)=true
def NFA.lang {a n} (A : NFA a n) (w : Word a) := ∃ p, A.run w p
def TCS0128 := ∃ d : Nat, d≥1 ∧ ∀ N ≥ 1, ∃ n ≥ N, ∃ (s : Nat) (A : NFA 2 s), s≥1 ∧ s≤n ∧
  (∀ w p q, A.run w p → A.run w q → p=q) ∧ ∀ (m : Nat) (B : NFA 2 m),
    (∀ w, B.lang w ↔ ¬ A.lang w) → 2^n≤m^d

def TCS7408 := Recursive fun x => ∃ (p : List Nat) (k : Nat), x=pair (natListCode p) (bin k) ∧ 2≤k ∧ p≠[] ∧
  ∃ w : Nat → Fin k, ∀ (h : Nat → Word k), (∀ i ∈ p, h i≠[]) → ∀ j : Nat,
    (List.range (p.flatMap h).length).map (fun t => w (j+t)) ≠ p.flatMap h
def TCS6644 := Recursive fun x => ∃ (a : Nat) (l r : Word a), 0<a ∧ x=codeNat a ++ pair (wordCode l) (wordCode r) ∧
  ¬ ∃ w : Nat → Word a, ∀ n, ∃ u v, w n=u++l++v ∧ w (n+1)=u++r++v
end AtlasA
end


/- Source: Atlas500/GroupA/Logic.lean -/
section
namespace AtlasA
def intCode (z : Int) := [decide (z<0)] ++ codeNat z.natAbs
def unaryNat (n : Nat) := List.replicate n true ++ [false]
inductive Fml (Atom : Type) where
  | atom (p : Atom) | neg (f : Fml Atom) | both (f g : Fml Atom)
  | ex (var : Nat) (f : Fml Atom)
def Fml.code {A} (enc : A → Bits) : Fml A → Bits
  | .atom p => [false,false] ++ enc p | .neg f => [false,true] ++ f.code enc
  | .both f g => [true,false] ++ f.code enc ++ g.code enc
  | .ex i f => [true,true] ++ codeNat i ++ f.code enc
def Fml.scoped {A} (args : A → List Nat) : Fml A → List Nat → Prop
  | .atom p, bound => ∀ i ∈ args p, i ∈ bound | .neg f, b => f.scoped args b
  | .both f g, b => f.scoped args b ∧ g.scoped args b | .ex i f, b => f.scoped args (i::b)
def Fml.all {A} (ok : A → Prop) (vars : Nat → Prop) : Fml A → Prop
  | .atom p => ok p | .neg f => f.all ok vars | .both f g => f.all ok vars ∧ g.all ok vars
  | .ex i f => vars i ∧ f.all ok vars
def Fml.eval {A D} (val : A → (Nat → D) → Prop) : Fml A → (Nat → D) → Prop
  | .atom p, v => val p v | .neg f, v => ¬ f.eval val v
  | .both f g, v => f.eval val v ∧ g.eval val v
  | .ex i f, v => ∃ x, f.eval val (Function.update v i x)

inductive Term where | var (n : Nat) | num (z : Int) | neg (t : Term) | add (s t : Term)
  | mul (s t : Term) | exp (t : Term)
def Term.vars : Term → List Nat
  | .var i => [i] | .num _ => [] | .neg t | .exp t => t.vars | .add s t | .mul s t => s.vars++t.vars
def Term.linear : Term → Prop
  | .var _ | .num _ => True | .neg t => t.linear | .add s t => s.linear ∧ t.linear | _ => False
def Term.code : Term → Bits
  | .var n => codeNat 0 ++ codeNat n | .num z => codeNat 1 ++ intCode z
  | .neg t => codeNat 2 ++ t.code | .add s t => codeNat 3 ++ s.code ++ t.code
  | .mul s t => codeNat 4 ++ s.code ++ t.code | .exp t => codeNat 5 ++ t.code
noncomputable def Term.real (v : Nat → ℝ) : Term → ℝ
  | .var n => v n | .num z => z | .neg t => -t.real v | .add s t => s.real v+t.real v
  | .mul s t => s.real v*t.real v | .exp t => Real.exp (t.real v)
def Term.integer (v : Nat → Int) : Term → Int
  | .var n => v n | .num z => z | .neg t => -t.integer v | .add s t => s.integer v+t.integer v
  | .mul s t => s.integer v*t.integer v | .exp _ => 0
inductive ArAtom where | lt (s t : Term) | eq (s t : Term) | prime (s : Term)
def ArAtom.vars : ArAtom → List Nat | .lt s t | .eq s t => s.vars++t.vars | .prime s => s.vars
def ArAtom.code : ArAtom → Bits
  | .lt s t => codeNat 0 ++ s.code ++ t.code
  | .eq s t => codeNat 1 ++ s.code ++ t.code | .prime s => codeNat 2 ++ s.code
def ArAtom.real : ArAtom → (Nat → ℝ) → Prop
  | .lt s t,v => s.real v<t.real v
  | .eq s t,v => s.real v=t.real v | .prime _,_ => False
def ArAtom.integer : ArAtom → (Nat → Int) → Prop
  | .lt s t,v => s.integer v<t.integer v
  | .eq s t,v => s.integer v=t.integer v | .prime t,v => let z:=t.integer v; z≥2 ∧ z.toNat.Prime
def TCS7230 := Recursive fun x => ∃ f : Fml ArAtom, x=f.code ArAtom.code ∧
  f.scoped ArAtom.vars [] ∧ f.all (fun p => match p with | .prime _ => False | _ => True) (fun _ => True) ∧
  f.eval ArAtom.real (fun _ => 0)
def TCS1992 := Recursive fun x => ∃ f : Fml ArAtom, x=f.code ArAtom.code ∧ f.scoped ArAtom.vars [] ∧
  f.all (fun p => match p with | .lt s t | .eq s t => s.linear ∧ t.linear | .prime t => t.linear) (fun _ => True) ∧
  f.eval ArAtom.integer (fun _ => 0)

abbrev SparsePoly (m : Nat) := List (Int × (Fin m → Nat))
def sparseCode {m} (p : SparsePoly m) := codeNat p.length ++ (p.map fun (z,v) =>
  intCode z ++ (List.ofFn fun i => codeNat (v i)).flatten).flatten
noncomputable def sparseVal {m} (x : Fin m → ℝ) (p : SparsePoly m) :=
  (p.map fun (z,e) => (z : ℝ) * ∏ i : Fin m, (x i)^(e i)).sum
/-- The verifier sees two delimited bit strings. Its clock counts both
inputs on every pair. A separate instance-only clock is checked on all
permitted witnesses. Malformed instances reject for all lengths. -/
def certificateVerifier (wellFormed yes : Lang) :=
  ∃ (V : TM) (C k D d : Nat), 1≤C ∧ 1≤k ∧ 1≤D ∧ 1≤d ∧ Deterministic V ∧
    let accepted := fun x w => ∃ r, V.exec (pair x w) (fun _ => false)
      (C*(x.length+w.length+1)^k) (initial V)=some r ∧ r.yes=true
    (∀ x w, ∃ r, V.exec (pair x w) (fun _ => false) (C*(x.length+w.length+1)^k) (initial V)=some r) ∧
    (∀ (x w : Bits), w.length≤C*(x.length+1)^k → ∃ r,
      V.exec (pair x w) (fun _ => false) (D*(x.length+1)^d) (initial V)=some r) ∧
    (∀ x w, accepted x w → wellFormed x) ∧
    ∀ x, yes x ↔ ∃ w, w.length≤C*(x.length+1)^k ∧ accepted x w

inductive ETRFormula (m : Nat)
  | truth (b : Bool) | atom (positive : Bool) (p : SparsePoly m)
  | neg (p : ETRFormula m) | both (p q : ETRFormula m) | either (p q : ETRFormula m)
def ETRFormula.code {m} : ETRFormula m → Bits
  | .truth b => codeNat 0 ++ [b] | .atom b p => codeNat 1 ++ [b] ++ sparseCode p
  | .neg p => codeNat 2 ++ p.code | .both p q => codeNat 3 ++ p.code ++ q.code
  | .either p q => codeNat 4 ++ p.code ++ q.code
noncomputable def ETRFormula.holds {m} (y : Fin m → ℝ) : ETRFormula m → Prop
  | .truth b => b=true | .atom b p => if b then 0<sparseVal y p else sparseVal y p=0
  | .neg p => ¬p.holds y | .both p q => p.holds y ∧ q.holds y | .either p q => p.holds y ∨ q.holds y
def TCS7363 := certificateVerifier
  (fun x => ∃ (m : Nat) (f : ETRFormula m), x=unaryNat m ++ f.code)
  (fun x => ∃ (m : Nat) (f : ETRFormula m), x=unaryNat m ++ f.code ∧ ∃ y, f.holds y)

inductive RAtom where | eq (i j : Nat) | rel (r : Nat) (xs : List Nat)
def RAtom.vars : RAtom → List Nat | .eq i j => [i,j] | .rel _ xs => xs
def RAtom.legal (sig : List Nat) : RAtom → Prop
  | .eq _ _ => True | .rel r xs => sig[r]?=some xs.length
def RAtom.code : RAtom → Bits
  | .eq i j => [false]++ codeNat i ++ codeNat j
  | .rel r xs => [true]++ codeNat r ++ codeNat xs.length ++ natListCode xs
def RAtom.val {D} (R : Nat → List D → Prop) : RAtom → (Nat → D) → Prop
  | .eq i j,v => v i=v j | .rel r xs,v => R r (xs.map v)
def relSentence (sig : List Nat) (f : Fml RAtom) := (∀ k ∈ sig, k≥1) ∧
  f.scoped RAtom.vars [] ∧ f.all (RAtom.legal sig) (fun _ => True)
def spectrum (f : Fml RAtom) (n : Nat) := ∃ (R : Nat → List (Fin n) → Prop) (v : Nat → Fin n), f.eval (RAtom.val R) v
def TCS7232 := ∀ s f, relSentence s f → ∃ t g, relSentence t g ∧ ∀ n ≥ 1, spectrum g n ↔ ¬ spectrum f n
def TCS7432 := Recursive fun x => ∃ (sig : List Nat) (f : Fml RAtom), x=pair (natListCode sig) (f.code RAtom.code) ∧
  sig[0]?=some 2 ∧ (∀ k ∈ sig, k=1 ∨ k=2) ∧ relSentence sig f ∧
  f.all (fun a => ∀ i ∈ a.vars, i<2) (fun i => i<2) ∧
  ∃ (D : Type) (v : Nat → D) (R : Nat → List D → Prop),
    (∀ a b c, R 0 [a,b] → R 0 [b,c] → R 0 [a,c]) ∧ f.eval (RAtom.val R) v

inductive Modal where | var (v : Nat) | bot | neg (p : Modal) | both (p q : Modal) | box (p : Modal)
def Modal.code : Modal → Bits
  | .var v => codeNat 0 ++ codeNat v | .bot => codeNat 1
  | .neg p => codeNat 2 ++ p.code | .both p q => codeNat 3 ++ p.code ++ q.code | .box p => codeNat 4 ++ p.code
def Modal.sub (s : Nat → Modal) : Modal → Modal
  | .var v => s v | .bot => .bot
  | .neg p => .neg (p.sub s) | .both p q => .both (p.sub s) (q.sub s) | .box p => .box (p.sub s)
def Modal.sat {D} (R : D → D → Prop) (val : Nat → D → Prop) : Modal → D → Prop
  | .var v,w => val v w | .bot,_ => False | .neg p,w => ¬ p.sat R val w
  | .both p q,w => p.sat R val w ∧ q.sat R val w | .box p,w => ∀ z, R w z → p.sat R val z
def TCS6643 := Recursive fun x => ∃ f : Modal, x=f.code ∧ ∃ s, ∀ (D : Type) (R : D→D→Prop) v w, (f.sub s).sat R v w

structure LengthAtom (r : Nat) where
  coeff : Fin r → Int
  bound : Int
  equality : Bool
def LengthAtom.code {r} (a : LengthAtom r) := [a.equality] ++ intCode a.bound ++ (List.ofFn fun i => intCode (a.coeff i)).flatten
def wordEqCode {a r} (u v : Pattern a r) := unaryNat a ++ unaryNat r ++ unaryNat u.length ++ unaryNat v.length ++
  ((u++v).flatMap fun s => fixed (a+r).log2.succ (scode s))
def TCS0163 := certificateVerifier
  (fun x => ∃ (a r : Nat) (u v : Pattern a r), a≥1 ∧ x=wordEqCode u v)
  (fun x => ∃ (a r : Nat) (u v : Pattern a r), a≥1 ∧ x=wordEqCode u v ∧ ∃ σ, subst σ u=subst σ v)
def TCS6562 := Recursive fun x => ∃ (a r : Nat) (eqs : List (Pattern a r × Pattern a r)) (cs : List (LengthAtom r)),
  a≥1 ∧ x=codeNat a ++ codeNat r ++ pair (tuple (eqs.map fun (u,v) => pair (patternCode u) (patternCode v))) (tuple (cs.map LengthAtom.code)) ∧
  ∃ σ : Fin r → Word a, (∀ e ∈ eqs, subst σ e.1=subst σ e.2) ∧ ∀ c ∈ cs,
    let z := ∑ i, c.coeff i * ((σ i).length : Int)
    if c.equality then z=c.bound else z≤c.bound

def recCode {k} (c u : Fin k → Int) := codeNat k ++ (List.ofFn fun i => intCode (c i)).flatten ++ (List.ofFn fun i => intCode (u i)).flatten
def recurrence {k} (c u : Fin k → Int) (v : Nat → Int) :=
  (∀ i : Fin k, v i.val=u i) ∧ ∀ t, v (t+k)=∑ j, c j*v (t+j.val)
def TCS5773 := Recursive fun x => ∃ (k : Nat) (c u : Fin k → Int), k≥1 ∧ x=recCode c u ∧
  ∃ v, recurrence c u v ∧ ∃ t, v t=0
def TCS6565 := Recursive fun x => ∃ (k : Nat) (c u : Fin k → Int), k≥1 ∧ x=recCode c u ∧
  ∃ v, recurrence c u v ∧ ∀ t, 0≤v t
end AtlasA
end


/- Source: Atlas500/GroupA/Graphs.lean -/
section
namespace AtlasA
attribute [local instance] Classical.propDecidable
def arcList {n} (g : Graph n) := (List.finRange n).flatMap fun i =>
  (List.finRange n).filterMap fun j => if g i j then some (i,j) else none
def undirectedList {n} (g : Graph n) := (arcList g).filter fun (i,j) => i<j
def plane {n} (g : Graph n) := ∃ p : Fin n → ℝ × ℝ, Function.Injective p ∧
  let onSeg := fun (u v : Fin n) (x : ℝ × ℝ) => ∃ t : ℝ, 0<t ∧ t<1 ∧
    x.1=(1-t)*(p u).1+t*(p v).1 ∧ x.2=(1-t)*(p u).2+t*(p v).2
  (∀ e ∈ undirectedList g, ∀ v, ¬onSeg e.1 e.2 (p v)) ∧
  ∀ e ∈ undirectedList g, ∀ f ∈ undirectedList g, e≠f → ¬ ∃ x, onSeg e.1 e.2 x ∧ onSeg f.1 f.2 x
def TCS5969 := ∃ L, P L ∧ ∀ (n : Nat) (g : Graph n), simple g → plane g →
  (L (graphCode g) ↔ ∃ col : Fin n → Fin n → Fin 3, (∀ i j, col i j=col j i) ∧
    ∀ i j k, g i j=true → g i k=true → j≠k → col i j≠col i k)
noncomputable def spannerExponent (c : ℝ) := sInf {a : ℝ | 0≤a ∧ ∃ (K : ℝ) (N : Nat), 0<K ∧ ∀ n ≥ max 1 N,
    ∀ g : Graph n, simple g → ∃ h : Graph n, simple h ∧ subgraph h g ∧ (edges h : ℝ) ≤ c*n ∧
    ∀ i j, reachable g i j → reachable h i j ∧
      ((distance h i j - distance g i j + 1 : Nat) : ℝ) ≤ K * (n : ℝ)^a}
def TCS6785 (answer : ℝ → ℝ) := ∀ c : ℝ, 1≤c → |answer c-spannerExponent c|≤1/100

/-- Certified endpoints with width at most 0.02 give a midpoint within 0.01. -/
theorem midpoint_error {L U x : ℝ} (lower : L≤x) (upper : x≤U) (width : U-L≤1/50) :
    |(L+U)/2-x|≤1/100 := by
  rw [abs_le]
  constructor <;> linarith
theorem spanner_of_bounds (L U : ℝ → ℝ)
    (certificate : ∀ c ≥ 1, L c≤spannerExponent c ∧ spannerExponent c≤U c ∧ U c-L c≤1/50) :
    TCS6785 (fun c => (L c+U c)/2) := by
  intro c hc
  obtain ⟨l,u,w⟩ := certificate c hc
  exact midpoint_error l u w

abbrev Capacity (n : Nat) := Fin n → Fin n → ℝ
def capacity {n} (c : Capacity n) := (∀ i j, 0≤c i j ∧ c i j=c j i) ∧ ∀ i, c i i=0
/-- Antisymmetric commodity flow; the sum of its absolute values charges shared undirected capacity. -/
def routable {k n} (c : Capacity n) (T : Fin k → Fin n) (d : Capacity k) :=
  ∃ F : Fin k → Fin k → Fin n → Fin n → ℝ,
    (∀ s t i j, F s t i j = -(F s t j i)) ∧
    (∀ s t, s<t → ∀ i, ∑ j, F s t i j = if i=T s then d s t else if i=T t then -d s t else 0) ∧
    ∀ i j, (∑ s, ∑ t, if s<t then |F s t i j| else 0) ≤ c i j
def TCS7380 := ∀ k ≥ 2, ∀ ε : ℝ, 0<ε → ε<1 → ∃ B : Nat,
  ∀ (n : Nat) (c : Capacity n) (T : Fin k → Fin n), capacity c → Function.Injective T →
  ∃ (m : Nat) (b : Capacity m) (U : Fin k → Fin m), m≤B ∧ capacity b ∧ Function.Injective U ∧
    ∀ d : Capacity k, capacity d →
      (routable c T d → routable b U d) ∧ (routable b U d → routable c T (fun i j => d i j/(1+ε)))

def hist {n} (p : Nat → Fin n) (i : Nat) := (List.range (i+1)).map p
def gameWin {n} (g : Graph n) (maxOwn : Fin n → Bool) (s : Fin n) (goal : (Nat → Fin n) → Prop) :=
  ∃ σ : List (Fin n) → Fin n, (∀ h i, h.getLast?=some i → maxOwn i=true → g i (σ h)=true) ∧
  ∀ p : Nat → Fin n, p 0=s → (∀ t, g (p t) (p (t+1))=true) →
    (∀ t, maxOwn (p t)=true → p (t+1)=σ (hist p t)) → goal p
def TCS4245 := P fun x => ∃ (n : Nat) (g : Graph n) (s : Fin n) (own : Fin n → Bool) (p : Fin n → Nat),
  x=unaryNat n ++ matrix g ++ List.ofFn own ++ (List.ofFn fun i => ucode (p i)).flatten ++ ucode (s.val+1) ∧
  (∀ i, ∃ j, g i j=true) ∧ gameWin g (fun i => !(own i)) s fun play =>
    let infinitely := fun d => ∀ t : Nat, ∃ j ≥ t, p (play j)=d
    ∃ d, infinitely d ∧ d%2=0 ∧ ∀ e, infinitely e → d≤e
def TCS6568 := P fun x => ∃ (n : Nat) (g : Graph n) (s : Fin n) (own : Fin n → Bool) (w : Fin n → Fin n → Int),
  x=codeNat n ++ codeNat (arcList g).length ++ codeNat (s.val+1) ++ List.ofFn own ++
    ((arcList g).flatMap fun (i,j) => codeNat (i.val+1) ++ codeNat (j.val+1) ++ codeNat (Int.toNat
      (if w i j≥0 then 2*w i j else -2*w i j-1))) ∧
  (∀ i, ∃ j, g i j=true) ∧ gameWin g own s fun play =>
    0 ≤ sSup {b : ℝ | ∃ N : Nat, b=sInf {a : ℝ | ∃ t ≥ N+1,
      a=(∑ i ∈ Finset.range t, (w (play i) (play (i+1)) : ℝ))/t}}

abbrev Prob := Set.Icc (0 : ℝ) 1
structure SGame (n : Nat) where
  kind : Fin n → Fin 5
  next : Fin n → Bool → Fin n
  zero : Fin n
  one : Fin n
  valid : (∀ i, kind i=3 ↔ i=zero) ∧ (∀ i, kind i=4 ↔ i=one)
abbrev Policy (n : Nat) := List (Fin n × Bool) → Fin n → Prob
noncomputable def SGame.hit {n} (g : SGame n) (maxP minP : Policy n) : Nat → List (Fin n × Bool) → Fin n → ℝ
  | 0,_,i => if i=g.one then 1 else 0
  | t+1,h,i => if i=g.one then 1 else if i=g.zero then 0 else
    let p : ℝ := if g.kind i=0 then maxP h i else if g.kind i=1 then minP h i else 1/2
    (1-p)*g.hit maxP minP t ((i,false)::h) (g.next i false) + p*g.hit maxP minP t ((i,true)::h) (g.next i true)
def TCS6567 := P fun x => ∃ (n : Nat) (g : SGame n) (s : Fin n) (r : RawQ), 0<r.2 ∧ 0≤r.1 ∧ r.1≤r.2 ∧
  x=codeNat n ++ codeNat s.val ++ rawQCode r ++ (List.ofFn fun i =>
    codeNat (g.kind i).val ++ codeNat (g.next i false).val ++ codeNat (g.next i true).val).flatten ∧
  rawQVal r < sSup {a : ℝ | ∃ σ, a=sInf {b : ℝ | ∃ τ, b=sSup (Set.range fun T => g.hit σ τ T [] s)}}

structure Discounted (a n : Nat) where
  start : Fin n
  moves : List (Fin n × Fin a × Fin n × ℚ)
  total : ∀ i j, ∃ t z, (i,j,t,z) ∈ moves
def Discounted.code {a n} (M : Discounted a n) := codeNat a ++ codeNat n ++ codeNat M.start.val ++
  tuple (M.moves.map fun (i,j,t,z) => codeNat i.val ++ codeNat j.val ++ codeNat t.val ++ ratCode z)
noncomputable def Discounted.value {a n} (M : Discounted a n) (discount : ℚ) (w : Nat → Fin a) :=
  sSup {v : ℝ | ∃ (p : Nat → Fin n) (z : Nat → ℚ), p 0=M.start ∧
    (∀ i, (p i,w i,p (i+1),z i) ∈ M.moves) ∧ v=∑' i : Nat, (discount : ℝ)^i*(z i : ℝ)}
def TCS5904 := Recursive fun x => ∃ (a n m : Nat) (A : Discounted a n) (B : Discounted a m) (l : ℚ),
  0<a ∧ 0<l ∧ l<1 ∧ x=ratCode l ++ pair A.code B.code ∧ ∀ w, A.value l w=B.value l w

def pathFeasible {n k} (g : Graph n) (S T : Fin k → Fin n) (paths : Fin k → List (Fin n)) :=
  (∀ i, (paths i).head?=some (S i) ∧ (paths i).getLast?=some (T i) ∧ (paths i).Nodup ∧
    (paths i).IsChain (fun a b => g a b=true)) ∧ ∀ i j, i≠j → (paths i).Disjoint (paths j)
def pathCost {n k} (paths : Fin k → List (Fin n)) := (List.ofFn fun i => (paths i).length-1).sum
def correctPaths {n k} (g : Graph n) (S T : Fin k → Fin n) (y : Bits) :=
  (y=[false] ∧ ¬ ∃ ps, pathFeasible g S T ps) ∨ ∃ ps, pathFeasible g S T ps ∧
    y=true::tuple (List.ofFn fun i => wordCode (ps i)) ∧ ∀ ps', pathFeasible g S T ps' → pathCost ps≤pathCost ps'
noncomputable def success (M : TM) (x : Bits) (budget : Nat) (ok : Bits → Prop) :=
  (allBits budget).countP (fun coins => decide (∃ r, M.exec x (fun i => coins.getD i false) budget (initial M)=some r ∧ ok r.output))
noncomputable def successB (M : TM) (x : Bits) (budget : Nat) (ok : Bits → Prop) :=
  (∀ ω, ∃ r, M.exec x ω budget (initial M)=some r) ∧ 3*success M x budget ok ≥ 2*2^budget
def TCS3263 := ∀ k ≥ 3, ∃ (M : TM) (c d : Nat), ∀ (n : Nat) (g : Graph n) (S T : Fin k → Fin n),
  simple g → connected g → (List.ofFn S ++ List.ofFn T).Nodup →
  successB M (graphCode g ++ (List.ofFn fun i => codeNat (S i).val ++ codeNat (T i).val).flatten) (poly c d n) (correctPaths g S T)

end AtlasA
end


/- Source: Atlas500/GroupA/Uniform.lean -/
section
namespace AtlasA
def circuitBytes (c : Circuit) := codeNat c.gates.length ++ (c.gates.flatMap fun g =>
  codeNat (match g.kind with | .and => 0 | .or => 1 | .neg => 2 | .const false => 3 | .const true => 4 | _ => 5) ++ codeNat g.wires.length ++ (g.wires.flatMap codeNat)) ++
    codeNat c.outs.length ++ c.outs.flatMap codeNat
def UniformNC (input : Nat → Nat) (answer : Nat → Bits → Bits → Prop) :=
  ∃ (G : TM) (B d k : Nat), Deterministic G ∧ ∀ n, ∃ (C : Circuit) (t : Nat) (r : Result),
    G.exec (List.replicate n true) (fun _ => false) t (initial G)=some r ∧ r.work≤B*logSize n ∧
    r.output=circuitBytes C ∧ C.valid (input n) .dm ∧ C.gates.length≤B*(n+2)^d ∧
    C.depth .dm (input n)≤B*(logSize n)^k ∧ ∀ x : Bits, x.length=input n → answer n x (C.eval .dm x)
def perfect {n} (g h : Graph n) := simple h ∧ subgraph h g ∧ ∀ i, ∃! j, h i j=true
def TCS6504 := UniformNC (fun n => n*n) fun n x y => y.length=1+n*n ∧ ∀ g : Graph n, simple g → x=matrix g →
  (∃ h, perfect g h ∧ y=true::matrix h) ∨ (y.head?=some false ∧ ¬ ∃ h, perfect g h)
def parentStep {n} (p : Fin n → Option (Fin n)) := fun u : Option (Fin n) => u.bind p
def ancestor {n} (p : Fin n → Option (Fin n)) (i j : Fin n) := ∃ k : Nat, (parentStep p)^[k] (some j)=some i
def TCS7172 := UniformNC (fun n => n*n) fun n x y => n≥1 → y.length=n*n.log2.succ ∧
  ∀ g : Graph n, simple g → x=matrix g → ∃ p : Fin n → Option (Fin n),
    y=(List.ofFn fun i => fixed n.log2.succ ((p i).elim 0 (fun j => j.val+1))).flatten ∧
    (∀ i, (∀ j, p i=some j → g i j=true) ∧ ∃ k : Nat, (parentStep p)^[k] (some i)=none) ∧
    ∀ i j, g i j=true → ancestor p i j ∨ ancestor p j i

abbrev ZPoint := Int × Int
def topples (pile : ZPoint → Nat) (v : ZPoint) := decide (4≤pile v)
def evolve (pile : ZPoint → Nat) (v : ZPoint) :=
  pile v - 4*(topples pile v).toNat + ([(1,0),(-1,0),(0,1),(0,-1)] : List ZPoint).foldl
    (fun a d => a+(topples pile (v.1+d.1,v.2+d.2)).toNat) 0
def Sand : Lang := fun x => ∃ (W H : Nat) (p q : Fin W × Fin H) (c : Fin W → Fin H → Fin 4),
  x=([W,H,p.1.val,p.2.val,q.1.val,q.2.val].flatMap codeNat) ++
    (List.ofFn fun j => (List.ofFn fun i => fixed 2 (c i j).val).flatten).flatten ∧
  let start := fun (v : ZPoint) => (if 0≤v.1 ∧ 0≤v.2 then
    if h : v.1.toNat<W ∧ v.2.toNat<H then (c ⟨_,h.1⟩ ⟨_,h.2⟩).val else 0 else 0) +
    (decide (v=((p.1.val : Int),(p.2.val : Int)))).toNat
  ∃ t : Nat, 4≤ (evolve^[t] start) (q.1.val,q.2.val)
def TCS7259 := UniformNC id fun _ x y => y=[true] ∧ Sand x ∨ y=[false] ∧ ¬Sand x

def EOLInput (n : Nat) (S P₀ : Circuit) := unaryNat n ++ pair (circuitBytes S) (circuitBytes P₀)
def goodEOL (n : Nat) (S P₀ : Circuit) := n≥1 ∧ S.valid n .dm ∧ P₀.valid n .dm ∧ S.outs.length=n ∧ P₀.outs.length=n ∧
  P₀.eval .dm (List.replicate n false)=List.replicate n false ∧ S.eval .dm (List.replicate n false)≠List.replicate n false
def eolAnswer (x y : Bits) := (y=[false] ∧ ¬∃ n S T, x=EOLInput n S T ∧ goodEOL n S T) ∨
  ∃ n S T v, x=EOLInput n S T ∧ goodEOL n S T ∧ y=true::v ∧ v.length=n ∧
    (T.eval .dm (S.eval .dm v)≠v ∨ (v≠List.replicate n false ∧ S.eval .dm (T.eval .dm v)≠v))
def unsigned (x : Bits) := x.foldl (fun z b => 2*z+b.toNat) 0
def TCS7532 := ∃ F G, FP F ∧ FP G ∧ ∀ x, ∃ (m r : Nat) (T V₀ : Circuit),
  0<m ∧ 0<r ∧ T.valid m .dm ∧ V₀.valid m .dm ∧ T.outs.length=m ∧ V₀.outs.length=r ∧
  F x=unaryNat m ++ unaryNat r ++ pair (circuitBytes T) (circuitBytes V₀) ∧
  ∀ w : Bits, w.length=m → unsigned (V₀.eval .dm w)≤unsigned (V₀.eval .dm (T.eval .dm w)) →
    eolAnswer x (G (pair x (true::w)))
end AtlasA
end


/-- The TCS-7532 predicate from this collection of definitions. -/
noncomputable def TCS500_A_Automata := @AtlasA.TCS7532


