-- Prove2me | Definitions.hex_bc.hex_91.Def_TCS500_A_Protocols
-- name    : TCS500_A_Protocols
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:18.594479+00:00
-- url     : https://prove2.me/theorems/bc9190dc-77cb-53b6-b12e-606132d216b5
-- title:
--   TCS500 · Byzantine protocols and S-combinator convertibility
-- statement:
--   Defines message histories and correctness for Byzantine protocols, and S-terms, their encodings and contextual rewriting.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0913, TCS-2753.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Starling.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Byzantine.lean

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations
import Mathlib.Logic.Relation

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupA/Starling.lean -/
section
/-! TCS-0913. The word problem for closed terms built only from S and application.
The rule is Barendregt's RTA problem 97: https://www.cs.tau.ac.il/~nachum/rtaloop/problems/97.html. -/
namespace AtlasA.Starling

inductive Term where
  | s
  | app (left right : Term)
  deriving DecidableEq, Repr

open Term

/-- One forward rewrite, including occurrences in either child of an application. -/
inductive Step : Term → Term → Prop where
  | contract (x y z : Term) : Step (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {x y : Term} (h : Step x y) (z : Term) : Step (app x z) (app y z)
  | right (x : Term) {y z : Term} (h : Step y z) : Step (app x y) (app x z)

abbrev Convertible := Relation.EqvGen Step

def Term.code : Term → Bits
  | s => [false]
  | app x y => true :: x.code ++ y.code

/-- Each tree is self-delimiting. A single zero separates the two prefix codes. -/
def pairCode (x y : Term) : Bits := x.code ++ [false] ++ y.code

/-- One deterministic, total Turing machine must decide the language. Inputs
without a valid pair encoding lie outside it and receive a negative answer. -/
def TCS0913 : Prop := Recursive fun w => ∃ x y, w = pairCode x y ∧ Convertible x y

end AtlasA.Starling
end


/- Source: Atlas500/GroupA/Byzantine.lean -/
section
/-! Synchronous rounds containing individually interleaved local operations,
sends, adaptive corruptions and Byzantine sends. Honest send events reach the
next round even if the signer is corrupted later in the same round. A local
program sees its opaque cryptographic handles, never their hidden messages. -/
namespace AtlasA.Byzantine
open Classical
noncomputable section
inductive Atom where
  | data (v : Nat)
  | signature (signer : Nat) (body : List Atom)
  | share (threshold signer : Nat) (body : List Atom)
  | certificate (threshold : Nat) (body : List Atom)
deriving Inhabited

abbrev Packet := List Atom
abbrev Handles := List Atom
inductive Ref where | ordinary (v : Nat) | handle (j : Nat)
def Ref.code : Ref → Bits | .ordinary v => true::codeNat v | .handle j => false::codeNat j
def refs (xs : List Ref) := tuple (xs.map Ref.code)
def resolve (limit : Nat) (db : Handles) : Ref → Option Atom
  | .ordinary v => if v<limit then some (.data v) else none
  | .handle j => db[j]?
def record (db : Handles) (a : Atom) : Handles :=
  match a with | .data _ => db | _ => if a∈db then db else db++[a]
def disclose (db : Handles) : Atom → Ref
  | .data x => .ordinary x | a => .handle (db.idxOf a)
inductive Op where
  | idle | finish | decide (b : Bool)
  | send (dest : Nat) (body : List Ref)
  | sign (body : List Ref) | share (q : Nat) (body : List Ref)
  | combine (q : Nat) (body : List Ref) (shares : List Nat)
  | checkSign (i h : Nat) (body : List Ref) | checkShare (q i h : Nat) (body : List Ref)
  | checkCert (q h : Nat) (body : List Ref)
def Op.code : Op → Bits
  | .idle => codeNat 0 | .finish => codeNat 1 | .decide b => codeNat 2 ++ [b]
  | .send i b => tuple [codeNat 3,bin i,refs b]
  | .sign b => tuple [codeNat 4,refs b] | .share q b => tuple [codeNat 5,bin q,refs b]
  | .combine q b ids => tuple [codeNat 6,bin q,refs b,tuple (ids.map bin)]
  | .checkSign i h b => tuple [codeNat 7,bin i,bin h,refs b]
  | .checkShare q i h b => tuple [codeNat 8,bin q,bin i,bin h,refs b]
  | .checkCert q h b => tuple [codeNat 9,bin q,bin h,refs b]
abbrev Protocol := Bits → Bits × Op
def uniform (P : Protocol) := Computed fun x => tuple [(P x).1,(P x).2.code]
abbrev Mail := Nat × Packet
structure Local where
  memory : Bits
  inbox : List Mail
  db : Handles
  reply : Bits
  decision : Option Bool
  finished : Bool
def fresh : Local := ⟨[],[],[],[],none,false⟩
def publicInfo : Atom → Bits
  | .data _ => codeNat 0 | .signature i _ => tuple [bin 1,bin i]
  | .share q i _ => tuple [bin 2,bin q,bin i] | .certificate q _ => tuple [bin 3,bin q]
def command (P : Protocol) (n t i r : Nat) (b : Bool) (s : Local) :=
  let inbox:=tuple (s.inbox.map fun (j,bs) => pair (bin j) (refs (bs.map (disclose s.db))))
  P (tuple [bin n,bin t,bin i,bin r,[b],s.memory,inbox,s.reply,tuple (s.db.map publicInfo)])
structure World (n : Nat) where
  round : Nat
  localState : Fin n → Local
  bad : Finset (Fin n)
  observed : Set Atom
  transit : List (Fin n × Fin n × Packet)
  words : Nat
  violation : Bool
def initialWorld (n : Nat) : World n := ⟨0,fun _ => fresh,∅,∅,[],0,false⟩
def setLocal {n} (s : World n) (i : Fin n) (v : Local) := {s with localState:=Function.update s.localState i v}
def send {n} (s : World n) (i j : Fin n) (bs : Packet) (honest : Bool) := {s with
  transit:=s.transit++[(i,j,bs)], observed:=s.observed ∪ {a | a∈bs}
  words:=s.words+(if honest then bs.length else 0)}
def signedBy (q : Nat) (bs : Packet) : Atom → Option Nat
  | .share h i a => if h=q ∧ a=bs then some i else none | _=>none
def shareCount (db : Handles) (q : Nat) (bs : Packet) (hs : List Nat) :=
  ((hs.filterMap fun j => db[j]?.bind (signedBy q bs)).eraseDups).length
def micro {n} (P : Protocol) (limit t : Nat) (x : Fin n → Bool) (s : World n) (i : Fin n) : World n :=
  let old:=s.localState i
  if i∈s.bad ∨ old.finished then s else
  let cmd:=command P n t (i.val+1) s.round (x i) old
  let l:={old with memory:=cmd.1,reply:=[]}
  let next:=setLocal s i l
  let fail:=setLocal s i {l with reply:=[false]}
  let bindBody:=fun (rs : List Ref) (f : Packet → World n) => (rs.mapM (resolve limit old.db)).elim fail f
  let output:=fun (a : Atom) => let db:=record l.db a
    setLocal s i {l with db,reply:=true::codeNat (db.idxOf a)}
  let check:=fun (h : Nat) (a : Atom) => setLocal s i {l with reply:=[decide (l.db[h]?=some a)]}
  match cmd.2 with
  | .idle => next
  | .finish => setLocal s i {l with finished:=true}
  | .decide b => if l.decision.isSome then {next with violation:=true} else setLocal s i {l with decision:=some b}
  | .send j rs => bindBody rs fun bs => if hj : 1≤j ∧ j≤n then
      if bs.isEmpty then fail else send next i ⟨j-1,by omega⟩ bs true else fail
  | .sign rs => bindBody rs fun bs=>output (.signature (i.val+1) bs)
  | .share q rs => bindBody rs fun bs=>if 1≤q ∧ q≤n then output (.share q (i.val+1) bs) else fail
  | .combine q rs hs => bindBody rs fun bs=>if 1≤q ∧ q≤n ∧ q≤shareCount l.db q bs hs then output (.certificate q bs) else fail
  | .checkSign j h rs => bindBody rs fun bs=>check h (.signature j bs)
  | .checkShare q j h rs => bindBody rs fun bs=>check h (.share q j bs)
  | .checkCert q h rs => bindBody rs fun bs=>check h (.certificate q bs)

inductive Knows {n} (limit : Nat) (s : World n) : Atom → Prop where
  | observed (a) : a∈s.observed → Knows limit s a
  | data (v) : v<limit → Knows limit s (.data v)
  | sign (i : Fin n) (bs) : i∈s.bad → (∀ a∈bs, Knows limit s a) → Knows limit s (.signature (i.val+1) bs)
  | share (q) (i : Fin n) (bs) : i∈s.bad → 1≤q → q≤n → (∀ a∈bs, Knows limit s a) → Knows limit s (.share q (i.val+1) bs)
  | cert (q : Nat) (bs : Packet) (ids : Finset (Fin n)) : 1 ≤ q → q ≤ ids.card → (∀ a∈bs, Knows limit s a) →
    (∀ i∈ids, Knows limit s (.share q (i.val+1) bs)) → Knows limit s (.certificate q bs)

inductive Event (n : Nat) where
  | tick (i : Fin n) | corrupt (i : Fin n)
  | byzantineSend (i j : Fin n) (bs : Packet)
  | nextRound (order : Fin n → List Mail → List Mail)
def closeRound {n} (s : World n) (order : Fin n → List Mail → List Mail) : World n :=
  if ∀ i, i∈s.bad ∨ (s.localState i).finished then
    {s with round:=s.round+1,transit:=[],localState:=fun i =>
      let l:=s.localState i
      let inbox:=(s.transit.filterMap fun (j,v,bs) => if i=v then some (j.val+1,bs) else none)
      let ordered:=order i inbox
      let received:=if ordered.Perm inbox then ordered else inbox
      {l with inbox:=received,db:=(received.flatMap Prod.snd).foldl record l.db,reply:=[],finished:=false}}
  else s
def act {n} (P : Protocol) (limit t : Nat) (x : Fin n → Bool) (s : World n) : Event n → World n
  | .tick i => micro P limit t x s i
  | .corrupt i => if i∈s.bad ∨ t≤s.bad.card then s else
      {s with bad:=insert i s.bad,observed:=s.observed ∪ {a | a∈(s.localState i).db}}
  | .byzantineSend i j bs => if i∈s.bad ∧ bs≠[] ∧ (∀ a∈bs, Knows limit s a) then send s i j bs false else s
  | .nextRound f => closeRound s f
/-- Corruption is allowed between two sends but cannot recall an earlier send. -/
theorem corrupt_preserves_transit {n} (P : Protocol) (L t : Nat) (x : Fin n → Bool)
    (s : World n) (i : Fin n) : (act P L t x s (.corrupt i)).transit=s.transit := by
  simp only [act]
  split <;> rfl

theorem send_accounting {n} (s : World n) (i j : Fin n) (bs : Packet) :
    (send s i j bs true).words=s.words+bs.length ∧ (send s i j bs false).words=s.words := by
  simp [send]

def trace {n} (P : Protocol) (L t : Nat) (x : Fin n → Bool) (e : Nat → Event n) : Nat → World n
  | 0 => initialWorld n | k+1 => act P L t x (trace P L t x e k) (e k)
def roundAttempt {n} : Event n → Prop | .nextRound _ => True | _=>False
def fair {n} (e : Nat → Event n) := (∀ k, ∃ l≥k, roundAttempt (e l)) ∧
  ∀ i : Fin n, ∀ k, ∃ l≥k, e l=.tick i

def TCS2753 := ∃ (P : Protocol) (C B : Nat), 1≤B ∧ uniform P ∧
  ∀ t : Nat, let n:=2*t+1
    ∀ (x : Fin n → Bool) (e : Nat → Event n), fair e →
      let s:=trace P ((n+2)^B) t x e
      let faulty:=(Finset.univ.filter (fun i => ∃ k, i∈(s k).bad))
      (∀ r : Nat, ∃ k, r≤(s k).round) ∧ (∀ k, (s k).violation=false ∧ (s k).words≤C*n*(faulty.card+1)) ∧
      ∃ b : Bool, (∀ i∉faulty, ∃ k, ((s k).localState i).decision=some b) ∧
        ∀ v : Bool, (∀ i∉faulty, x i=v) → b=v
end
end AtlasA.Byzantine
end


/-- The TCS-0913 predicate from this collection of definitions. -/
noncomputable def TCS500_A_Protocols := @AtlasA.Starling.TCS0913


