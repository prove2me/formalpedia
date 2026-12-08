-- Prove2me | Definitions.hex_f0.hex_16.Def_TCS500_C_ArithmeticLogic
-- name    : TCS500_C_ArithmeticLogic
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:47:01.954805+00:00
-- url     : https://prove2.me/theorems/f016fd0a-655b-54dd-8855-63fe1bced58d
-- title:
--   TCS500 · Bounded arithmetic, first-order proofs and finite sums
-- statement:
--   Defines formal languages and proof checking for bounded arithmetic, polynomial-time functions and finite-sums predicates.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-1098, TCS-1099, TCS-6649.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/BoundedArithmetic.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/FirstOrderProof.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Hindman.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/PV.lean

import Definitions.hex_30.hex_ef.Def_TCS500_C_Machines

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupC/BoundedArithmetic.lean -/
section
namespace Atlas500.GroupC
namespace BA
inductive Term where
  | v (i : ℕ) | zero | one | add (a b : Term) | mul (a b : Term)
  | smash (a b : Term) | half (a : Term) | len (a : Term)
inductive Fml where
  | atom (order : Bool) (s t : Term) | neg (p : Fml) | conj (p q : Fml) | disj (p q : Fml)
  | quant (existsQ : Bool) (bound : Option Term) (body : Fml)
structure Model (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  smash : A → A → A
  len : A → A
  half : A → A
  le : A → A → Prop
def subst {A : Type} (M : Model A) (v : ℕ → A) : Term → A
  | .v i => v i | .zero => M.zero | .one => M.one | .add a b => M.add (subst M v a) (subst M v b)
  | .mul a b => M.mul (subst M v a) (subst M v b) | .smash a b => M.smash (subst M v a) (subst M v b)
  | .half a => M.half (subst M v a) | .len a => M.len (subst M v a)
def push {A : Type} (x : A) (v : ℕ → A) : ℕ → A | 0 => x | n+1 => v n
def holds {A : Type} (M : Model A) : Fml → (ℕ → A) → Prop
  | .atom o s t,v => if o then M.le (subst M v s) (subst M v t) else subst M v s=subst M v t
  | .neg p,v => ¬holds M p v
  | .conj p q,v => holds M p v ∧ holds M q v
  | .disj p q,v => holds M p v ∨ holds M q v
  | .quant isEx b p,v =>
    let ok (x : A) := ∀ t, b=some t → M.le x (subst M v t)
    if isEx then ∃ x, ok x ∧ holds M p (push x v) else ∀ x, ok x → holds M p (push x v)
inductive Class : ℕ → Bool → Fml → Prop
  | atom (r p o s t) : Class r p (.atom o s t)
  | conj {r p a b} : Class r p a → Class r p b → Class r p (.conj a b)
  | disj {r p a b} : Class r p a → Class r p b → Class r p (.disj a b)
  | neg {r p a} : Class r (!p) a → Class r p (.neg a)
  | sharp {r p q t a} : Class r p a → Class r p (.quant q (some (.len t)) a)
  | raise {r p q a} : Class r p a → Class (r+1) q a
  | bound {r p t a} : Class (r+1) p a → Class (r+1) p (.quant p (some t) a)
def basic {A : Type} (M : Model A) : Prop :=
  let l := M.le; let z := M.zero; let o := M.one; let h := M.half; let lg := M.len
  let u := M.add; let m := M.mul; let sm := M.smash; let s x := u x o; let dbl x := m (u o o) x
  ∀ a b c d : A,
  (l a b → l a (s b)) ∧ a ≠ s a ∧ l z a ∧ (l a b → a ≠ b → l (s a) b) ∧
  (a ≠ z → dbl a ≠ z) ∧ (l a b ∨ l b a) ∧ (l a b → l b a → a=b) ∧
  (l a b → l b c → l a c) ∧ l a (u a b) ∧ (l a b → a ≠ b → l (s (dbl a)) (dbl b) ∧ s (dbl a) ≠ dbl b) ∧
  u a b=u b a ∧ u a z=a ∧ u a (s b)=s (u a b) ∧ u (u a b) c=u a (u b c) ∧
  (l (u a b) (u a c) → l b c) ∧ m a z=z ∧ m a (s b)=u (m a b) a ∧ m a b=m b a ∧
  m a (u b c)=u (m a b) (m a c) ∧ (l o a → (l (m a b) (m a c) ↔ l b c)) ∧
  lg z=z ∧ lg o=o ∧ (l a b → l (lg a) (lg b)) ∧
  (a ≠ z → lg (dbl a)=s (lg a) ∧ lg (s (dbl a))=s (lg a)) ∧
  lg (sm a b)=s (m (lg a) (lg b)) ∧ sm z a=o ∧
  (a ≠ z → sm o (dbl a)=dbl (sm o a) ∧ sm o (s (dbl a))=dbl (sm o a)) ∧
  sm a b=sm b a ∧ (lg a=lg b → sm a c=sm b c) ∧
  (lg a=u (lg b) (lg c) → sm a d=m (sm b d) (sm c d)) ∧
  (a ≠ z → lg a=s (lg (h a))) ∧ (a=h b ↔ dbl a=b ∨ s (dbl a)=b)
def Term.scoped (depth : ℕ) : Term → Prop
  | .v i => i < depth
  | .zero | .one => True
  | .add a b | .mul a b | .smash a b => a.scoped depth ∧ b.scoped depth
  | .len a | .half a => a.scoped depth
def Fml.scoped (depth : ℕ) : Fml → Prop
  | .atom _ s t => s.scoped depth ∧ t.scoped depth
  | .neg p => p.scoped depth
  | .conj p q | .disj p q => p.scoped depth ∧ q.scoped depth
  | .quant _ b p => (∀ t, b=some t → t.scoped depth) ∧ p.scoped (depth+1)

def theory (r : ℕ) (p : Fml) : Prop := ∀ (A : Type) (M : Model A), basic M →
  (∀ f, Class r true f → ∀ v : ℕ → A, holds M f (push M.zero v) →
    (∀ x, holds M f (push x v) → holds M f (push (M.add x M.one) v)) → ∀ x, holds M f (push x v)) →
  ∀ v, holds M p v
end BA
def TCS1099 : Prop := ∃ (i j : ℕ) (p : BA.Fml), 1 ≤ j ∧ j < i ∧ p.scoped 0 ∧ BA.theory i p ∧ ¬BA.theory j p
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/FirstOrderProof.lean -/
section
namespace Atlas500.GroupC.FirstOrderProof

/-- Finite first-order syntax. A function symbol fixes the arity of its argument list. -/
inductive Term (Sig : ℕ → Type) where
  | var (v : ℕ)
  | app {n : ℕ} (f : Sig n) (args : Fin n → Term Sig)

inductive Formula (Sig : ℕ → Type) where
  | eq (s t : Term Sig)
  | le (s t : Term Sig)
  | bot
  | imp (p q : Formula Sig)
  | all (v : ℕ) (p : Formula Sig)

namespace Term
variable {Sig : ℕ → Type}
def occurs (x : ℕ) : Term Sig → Prop
  | .var y => x=y
  | .app _ args => ∃ i, occurs x (args i)
def sub (x : ℕ) (t : Term Sig) : Term Sig → Term Sig
  | .var y => if x=y then t else .var y
  | .app f args => .app f (fun i => sub x t (args i))
end Term

namespace Formula
variable {Sig : ℕ → Type}
def free (x : ℕ) : Formula Sig → Prop
  | .eq a b | .le a b => a.occurs x ∨ b.occurs x
  | .bot => False
  | .imp a b => free x a ∨ free x b
  | .all y p => x≠y ∧ free x p

/-- Substitution is used only with the accompanying capture check. Bound variables
can always be renamed using a fresh natural-number variable. -/
def freeFor (x : ℕ) (t : Term Sig) : Formula Sig → Prop
  | .eq .. | .le .. | .bot => True
  | .imp a b => freeFor x t a ∧ freeFor x t b
  | .all y p => x≠y → (free x p → ¬t.occurs y) ∧ freeFor x t p
def sub (x : ℕ) (t : Term Sig) : Formula Sig → Formula Sig
  | .eq a b => .eq (a.sub x t) (b.sub x t)
  | .le a b => .le (a.sub x t) (b.sub x t)
  | .bot => .bot
  | .imp a b => .imp (sub x t a) (sub x t b)
  | .all y p => .all y (if x=y then p else sub x t p)
end Formula

/-- Classical natural deduction with equality. There is no rule for arbitrary true
sentences, arithmetic validity, or infinitary inference. Theory axioms are closed. -/
inductive Derives {Sig : ℕ → Type} (axiomOf : Formula Sig → Prop) :
    List (Formula Sig) → Formula Sig → Prop
  | ax {Γ p} : axiomOf p → Derives axiomOf Γ p
  | hyp {Γ p} : p ∈ Γ → Derives axiomOf Γ p
  | impI {Γ p q} : Derives axiomOf (p::Γ) q → Derives axiomOf Γ (.imp p q)
  | impE {Γ p q} : Derives axiomOf Γ (.imp p q) → Derives axiomOf Γ p → Derives axiomOf Γ q
  | classical {Γ p} : Derives axiomOf Γ (.imp (.imp p .bot) .bot) → Derives axiomOf Γ p
  | allI {Γ x p} : (∀ q ∈ Γ, ¬q.free x) → Derives axiomOf Γ p → Derives axiomOf Γ (.all x p)
  | allE {Γ x p} (t : Term Sig) : p.freeFor x t → Derives axiomOf Γ (.all x p) →
      Derives axiomOf Γ (p.sub x t)
  | refl {Γ} (t : Term Sig) : Derives axiomOf Γ (.eq t t)
  | eqE {Γ x s t} (p : Formula Sig) : p.freeFor x s → p.freeFor x t →
      Derives axiomOf Γ (.eq s t) → Derives axiomOf Γ (p.sub x s) → Derives axiomOf Γ (p.sub x t)

/-- Binders allocate a fresh variable index. These functions build finite syntax,
then discard the index supply; they are not additional proof rules. -/
abbrev Build (Sig : ℕ → Type) := ℕ → Formula Sig
namespace Build
variable {Sig : ℕ → Type}
def eq (a b : Term Sig) : Build Sig := fun _ => .eq a b
def le (a b : Term Sig) : Build Sig := fun _ => .le a b
def neg (p : Build Sig) : Build Sig := fun n => .imp (p n) .bot
def imp (p q : Build Sig) : Build Sig := fun n => .imp (p n) (q n)
def conj (p q : Build Sig) : Build Sig := neg (imp p (neg q))
def disj (p q : Build Sig) : Build Sig := imp (neg p) q
def iff (p q : Build Sig) : Build Sig := conj (imp p q) (imp q p)
def all (f : Term Sig → Build Sig) : Build Sig := fun n => .all n (f (.var n) (n+1))
def ex (f : Term Sig → Build Sig) : Build Sig := neg (all fun x => neg (f x))
def allArgs : (n : ℕ) → ((Fin n → Term Sig) → Build Sig) → Build Sig
  | 0, f => f Fin.elim0
  | n+1, f => all (fun x => allArgs n (fun xs => f (Fin.cons x xs)))
def andList (fs : List (Build Sig)) : Build Sig := fs.foldr conj (fun _ => .imp .bot .bot)
end Build
end Atlas500.GroupC.FirstOrderProof
end


/- Source: Atlas500/GroupC/Hindman.lean -/
section
namespace Atlas500.GroupC
namespace RCA
/-! An extensional Henkin model identifies its set sort with a family of subsets
of its number sort. All arithmetic, sequence lengths, program counters and
computation traces below are interpreted inside that number sort. -/
structure Model (N : Type) where
  z : N
  s : N → N
  add : N → N → N
  mul : N → N → N
  sets : Set (Set N)
def Model.lt {N} (M : Model N) (x y : N) := ∃ t, M.add x (M.s t)=y
def Model.le {N} (M : Model N) (x y : N) := M.lt x y ∨ x=y
def robinson {N} (M : Model N) : Prop := M.sets.Nonempty ∧ ∀ x y,
  M.s x≠M.z ∧ (M.s x=M.s y → x=y) ∧ (x≠M.z → ∃ t, x=M.s t) ∧
  M.add x M.z=x ∧ M.add x (M.s y)=M.s (M.add x y) ∧
  M.mul x M.z=M.z ∧ M.mul x (M.s y)=M.add (M.mul x y) x
inductive Tm where
  | var (i : ℕ) | z | s (a : Tm) | add (a b : Tm) | mul (a b : Tm)
def Tm.val {N} (M : Model N) (v : ℕ → N) : Tm → N
  | .var i => v i | .z => M.z | .s a => M.s (a.val M v)
  | .add a b => M.add (a.val M v) (b.val M v) | .mul a b => M.mul (a.val M v) (b.val M v)
inductive Fm where
  | eq (s t : Tm) | mem (t : Tm) (i : ℕ) | eqSet (i j : ℕ) | neg (a : Fm)
  | conj (a b : Fm) | quant (ex : Bool) (bound : Option Tm) (body : Fm)
def bounded : Fm → Bool
  | .neg a => bounded a | .conj a b => bounded a && bounded b
  | .quant _ (some _) a => bounded a | .quant _ none _ => false | _ => true
inductive Class (ex : Bool) : Fm → Prop
  | base {f} : bounded f=true → Class ex f
  | block {f} : Class ex f → Class ex (.quant ex none f)
def Fm.holds {N} (M : Model N) (S : ℕ → Set N) (v : ℕ → N) : Fm → Prop
  | .eq a b => a.val M v=b.val M v | .mem a i => a.val M v ∈ S i | .eqSet i j => S i=S j
  | .neg a => ¬a.holds M S v | .conj a b => a.holds M S v ∧ b.holds M S v
  | .quant ex b a =>
    let guard x := ∀ t, b=some t → M.le x (t.val M v)
    if ex then ∃ x, guard x ∧ a.holds M S (BA.push x v) else ∀ x, guard x → a.holds M S (BA.push x v)
def rca {N} (M : Model N) : Prop := robinson M ∧ ∀ (S : ℕ → Set N), (∀ i, S i ∈ M.sets) →
  ∀ (v : ℕ → N) (f : Fm), Class true f →
    let F x := f.holds M S (BA.push x v)
    (F M.z → (∀ x, F x → F (M.s x)) → ∀ x, F x) ∧
    (∀ g, Class false g → (∀ x, F x ↔ Fm.holds M S (BA.push x v) g) →
       ∃ Z ∈ M.sets, ∀ x, x ∈ Z ↔ F x)

def pair {N} (M : Model N) (a b p : N) :=
  ∃ u, M.mul (M.s (M.s M.z)) u=M.mul (M.add a b) (M.s (M.add a b)) ∧ p=M.add u b
/-- Gödel's beta representation with the length explicitly paired into the code. -/
def shape {N} (M : Model N) (seq len b c : N) := ∃ v, pair M len v seq ∧ pair M b c v
def lengthIs {N} (M : Model N) (seq len : N) := ∃ b c, shape M seq len b c
def atIndex {N} (M : Model N) (seq i x : N) := ∃ len b c, shape M seq len b c ∧ M.lt i len ∧
  let divisor := M.s (M.mul (M.s i) c)
  M.lt x divisor ∧ ∃ q, b=M.add (M.mul q divisor) x
def entry {N} (M : Model N) (G : Set N) (x y : N) := ∃ p ∈ G, pair M x y p
def finiteSum {N} (M : Model N) (seq r total : N) := ∃ sums, lengthIs M sums (M.s r) ∧
  atIndex M sums M.z M.z ∧ atIndex M sums r total ∧
  ∀ i, M.lt i r → ∃ a b, atIndex M sums i a ∧ atIndex M seq i b ∧ atIndex M sums (M.s i) (M.add a b)
def hindman {N} (M : Model N) : Prop := ∀ k, M.lt M.z k → ∀ G ∈ M.sets,
  (∀ b ∈ G, ∃ x y, M.lt M.z x ∧ M.lt y k ∧ pair M x y b) →
  (∀ x, M.lt M.z x → ∃ y, M.lt y k ∧ entry M G x y ∧ ∀ z, entry M G x z → z=y) →
  ∃ H ∈ M.sets, ∃ color, M.lt color k ∧ (∀ x ∈ H, M.lt M.z x) ∧
  (∀ b, ∃ h ∈ H, M.lt b h) ∧ ∀ seq r, lengthIs M seq r → M.lt M.z r →
    (∀ i, M.lt i r → ∃ h ∈ H, atIndex M seq i h) →
    (∀ i, M.lt (M.s i) r → ∃ a b, atIndex M seq i a ∧ atIndex M seq (M.s i) b ∧ M.lt a b) →
    ∀ total, finiteSum M seq r total → entry M G total color

/-- A deterministic oracle Turing machine has a work tape and a query tape. Both
are semi-infinite binary tapes with blank zero. A tape is represented internally
by its little-endian bit mask, with finite support in the model. Reading, writing
and moving below are arithmetic predicates over the number sort. -/
def powerOfTwo {N} (M : Model N) (i v : N) : Prop :=
  ∃ a, lengthIs M a (M.s i) ∧ atIndex M a M.z (M.s M.z) ∧ atIndex M a i v ∧
    ∀ j, M.lt j i → ∃ x, atIndex M a j x ∧ atIndex M a (M.s j) (M.add x x)

def tapeBit {N} (M : Model N) (tape pos bit : N) : Prop :=
  (bit=M.z ∨ bit=M.s M.z) ∧ ∃ v r q, powerOfTwo M pos v ∧ M.lt r v ∧
    tape=M.add r (M.mul v (M.add (M.add q q) bit))

def writeCell {N} (M : Model N) (tape pos old newBit updated : N) : Prop :=
  (newBit=M.z ∨ newBit=M.s M.z) ∧ ∃ v, powerOfTwo M pos v ∧
    ((old=newBit ∧ tape=updated) ∨ (old=M.z ∧ newBit=M.s M.z ∧ updated=M.add tape v) ∨
     (old=M.s M.z ∧ newBit=M.z ∧ tape=M.add updated v))

def headMove {N} (M : Model N) (pos instruction next : N) : Prop :=
  (instruction=M.z ∧ next=pos) ∨ (instruction=M.s M.z ∧ next=M.s pos) ∨
  (instruction=M.s (M.s M.z) ∧ ((pos=M.z ∧ next=M.z) ∨ pos=M.s next))

def five {N} (M : Model N) (code a b c d e : N) : Prop :=
  ∃ v w x, pair M a v code ∧ pair M b w v ∧ pair M c x w ∧ pair M d e x

def configuration {N} (M : Model N) (trace time pc work wpos query qpos : N) :=
  ∃ c, atIndex M trace time c ∧ five M c pc work wpos query qpos

/-- A sequence indexed by 4⋅state + 2⋅work-bit + query-bit. Each entry pairs
a tag with its payload: halt, write/move/jump, or oracle-branch on the current
query tape. Ill-formed instructions have no transition. This is one fixed
enumeration; no unbounded oracle or external interpretation of a trace is used. -/
def instruction {N} (M : Model N) (prog pc workBit queryBit tag payload : N) :=
  let two := M.s (M.s M.z)
  ∃ ins, atIndex M prog (M.add (M.add (M.mul (M.mul two two) pc) (M.mul two workBit)) queryBit) ins ∧
    pair M tag payload ins

def compute {N} (M : Model N) (e input : N) (O : N → Prop) (output : Option N) : Prop :=
  ∃ trace t, lengthIs M trace (M.s t) ∧ configuration M trace M.z M.z input M.z M.z M.z ∧
  (∃ pc w i q j a b payload, configuration M trace t pc w i q j ∧
    tapeBit M w i a ∧ tapeBit M q j b ∧ instruction M e pc a b M.z payload ∧
    ∀ v, output=some v → w=v) ∧
  ∀ h, M.lt h t → ∃ pc w i q j pc' w' i' q' j' a b tag payload,
    configuration M trace h pc w i q j ∧ configuration M trace (M.s h) pc' w' i' q' j' ∧
    tapeBit M w i a ∧ tapeBit M q j b ∧ instruction M e pc a b tag payload ∧
    ((tag=M.s M.z ∧ ∃ wa wb da db, five M payload pc' wa wb da db ∧
       writeCell M w i a wa w' ∧ writeCell M q j b wb q' ∧ headMove M i da i' ∧ headMove M j db j') ∨
     (tag=M.s (M.s M.z) ∧ w'=w ∧ i'=i ∧ q'=q ∧ j'=j ∧
       ∃ yes no, pair M yes no payload ∧ ((O q ∧ pc'=yes) ∨ (¬O q ∧ pc'=no))))

def halts {N} (M : Model N) (e : N) (O : N → Prop) := compute M e e O none

def omegaJump {N} (M : Model N) := ∀ X ∈ M.sets, ∃ Y ∈ M.sets,
  (∀ e, entry M Y M.z e ↔ e ∈ X) ∧ ∀ j e, entry M Y (M.s j) e ↔ halts M e (entry M Y j)
end RCA

/-- First-order completeness for the two sorts identifies this Henkin
consequence with existence of the card's finite formal derivation. -/
def TCS6649 : Prop := ∀ (N : Type) (M : RCA.Model N), RCA.rca M → RCA.hindman M → RCA.omegaJump M
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/PV.lean -/
section
namespace Atlas500.GroupC
namespace PV
/-! Finite syntax for Jeřábek's presentation. Symbol and term arities are
intrinsic; in particular, a bounded-recursion symbol is its construction tree.
Models are arbitrary first-order structures and can have nonstandard numbers. -/
mutual
  inductive Sym : ℕ → Type where
    | zero : Sym 0 | succ : Sym 1 | add : Sym 2 | mul : Sym 2
    | len : Sym 1 | shift : Sym 2 | smash : Sym 2
    | named {n} (t : Term n) : Sym n
    | recB {n} (g : Sym n) (h₀ h₁ : Sym (n+2)) (b : Sym (n+1)) : Sym (n+1)
  inductive Term : ℕ → Type where
    | var {n} (i : Fin n) : Term n
    | app {n k} (f : Sym k) (args : Args n k) : Term n
  inductive Args : ℕ → ℕ → Type where
    | nil {n} : Args n 0
    | cons {n k} (t : Term n) (ts : Args n k) : Args n (k+1)
end
def primitive {n} : Sym n → Bool
  | .named _ | .recB .. => false
  | _ => true
mutual
  def Term.base {n} : Term n → Bool
    | .var _ => true | .app s v => primitive s && v.base
  def Args.base {n k} : Args n k → Bool
    | .nil => true | .cons h t => h.base && t.base
end
inductive Form : ℕ → Type where
  | atom {n} (le : Bool) (u v : Term n) : Form n
  | neg {n} (f : Form n) : Form n
  | conj {n} (f g : Form n) : Form n
  | sharpEx {n} (b : Term n) (f : Form (n+1)) : Form n
def Form.base {n} : Form n → Bool
  | .atom _ u v => u.base && v.base | .neg f => f.base | .conj f g => f.base && g.base
  | .sharpEx b f => b.base && f.base
def Form.qfree {n} : Form n → Bool
  | .atom .. => true | .neg f => f.qfree | .conj f g => f.qfree && g.qfree | .sharpEx .. => false

namespace Proof
open FirstOrderProof
abbrev T := FirstOrderProof.Term Sym
abbrev F := Build Sym
open Build
local infix:50 " ≐ " => Build.eq
local infix:50 " ≼ " => Build.le
local infixr:40 " ⋏ " => Build.conj
local infixr:35 " ⋎ " => Build.disj
local infixr:32 " ⟶ " => Build.imp
local infix:30 " ⟷ " => Build.iff

def z : T := .app .zero Fin.elim0
def S (x : T) : T := .app .succ (fun _ => x)
def len (x : T) : T := .app .len (fun _ => x)
def op (f : Sym 2) (x y : T) : T := .app f (Fin.cons x (fun _ => y))
def one := S z
def two := S one
def three := S two
def half (x : T) := op .shift x one
def dbl (x : T) := op .mul two x
def lt (x y : T) := (x ≼ y) ⋏ neg (x ≐ y)
local infixl:65 " +ᵖ " => op Sym.add
local infixl:70 " *ᵖ " => op Sym.mul
local infixl:75 " ⋙ " => op Sym.shift
local infixl:75 " ♯ " => op Sym.smash

mutual
  def fromTerm {n} (env : Fin n → T) : PV.Term n → T
    | .var v => env v
    | .app f args => .app f (fromArgs env args)
  def fromArgs {n k} (env : Fin n → T) : PV.Args n k → Fin k → T
    | .nil => Fin.elim0
    | .cons a as => Fin.cons (fromTerm env a) (fromArgs env as)
end

def fromForm {n} (f : PV.Form n) (env : Fin n → T) : F :=
  match f with
  | .atom order s t => if order then fromTerm env s ≼ fromTerm env t else fromTerm env s ≐ fromTerm env t
  | .neg f => neg (fromForm f env)
  | .conj p q => fromForm p env ⋏ fromForm q env
  | .sharpEx t f => ex (fun y => (y ≼ len (fromTerm env t)) ⋏ fromForm f (Fin.cons y env))

def basic : F := all fun x => all fun y => andList [
  x +ᵖ z ≐ x, x +ᵖ S y ≐ S (x +ᵖ y), x *ᵖ z ≐ z, x *ᵖ S y ≐ (x *ᵖ y) +ᵖ x,
  z ≼ x, (S y ≼ x) ⟷ lt y x, x ⋙ z ≐ x,
  (x ⋙ y ≐ dbl (x ⋙ S y)) ⋎ (x ⋙ y ≐ S (dbl (x ⋙ S y))),
  len z ≐ z, neg (x ≐ z) ⟶ (len x ≐ S (len (half x))), z ♯ one ≐ one,
  neg (x ≐ z) ⟶ ((x ♯ one ≐ dbl (half x ♯ one)) ⋏ (y ♯ x ≐ (y ♯ one) *ᵖ (y ♯ half x))) ]

def induction {n} (p : PV.Form (n+1)) (binary : Bool) : F :=
  allArgs n fun xs =>
    let atX := fun x => fromForm p (Fin.cons x xs)
    (atX z ⋏ (all fun x => if binary then atX (half x) ⟶ atX x else atX x ⟶ atX (S x))) ⟶ all atX

def naming {n} (t : PV.Term n) : F := allArgs n fun xs => FirstOrderProof.Term.app (.named t) xs ≐ fromTerm xs t

def recursion {n} (g : Sym n) (h₀ h₁ : Sym (n+2)) (b : Sym (n+1)) : F :=
  allArgs n fun xs => all fun y =>
    let r := fun u => FirstOrderProof.Term.app (.recB g h₀ h₁ b) (Fin.snoc xs u)
    let bound := fun u => FirstOrderProof.Term.app b (Fin.snoc xs u)
    let step := fun h => FirstOrderProof.Term.app h (Fin.snoc (Fin.snoc xs y) (r y))
    andList [ r y ≼ bound y, ((FirstOrderProof.Term.app g xs) ≼ bound z) ⟶ (r z ≐ .app g xs),
      (neg (y ≐ z) ⋏ (step h₀ ≼ bound (dbl y))) ⟶ (r (dbl y) ≐ step h₀),
      (step h₁ ≼ bound (S (dbl y))) ⟶ (r (S (dbl y)) ≐ step h₁) ]

inductive Axiom : FirstOrderProof.Formula Sym → Prop
  | arithmetic : Axiom (basic 0)
  | sharpInd {n} (p : PV.Form (n+1)) : p.base=true → Axiom (induction p false 0)
  | name {n} (t : PV.Term n) : Axiom (naming t 0)
  | recB {n} (g : Sym n) (h₀ h₁ : Sym (n+2)) (b : Sym (n+1)) : Axiom (recursion g h₀ h₁ b 0)
  | polyInd {n} (p : PV.Form (n+1)) : p.qfree=true → Axiom (induction p true 0)

/-- The input-format check and Boolean evaluation form an object-language formula.
All field variables have the published sharp bound len(F); the numeric truth table
has its own bound. Arithmetic here builds terms, including on nonstandard inputs. -/
def sat (input a : T) : F :=
  let l := len input
  let top := one ♯ input
  let bit := fun x i => (x ⋙ i) ≐ (dbl (x ⋙ S i) +ᵖ one)
  let someSmall := fun (p : T → F) => ex (fun v => (v ≼ l) ⋏ p v)
  let allSmall := fun (p : T → F) => all (fun v => (v ≼ l) ⟶ p v)
  someSmall fun w => someSmall fun d => someSmall fun m => someSmall fun e => ex fun v =>
    let P := top ⋙ d
    let high := fun j => input ⋙ (w +ᵖ one +ᵖ (j *ᵖ w))
    let field := fun j r => lt r P ⋏ (high j ≐ (P *ᵖ high (j +ᵖ one)) +ᵖ r)
    let record := fun i tag u v' => field (one +ᵖ (three *ᵖ i)) tag ⋏ field (two +ᵖ (three *ᵖ i)) u ⋏
      field (three +ᵖ (three *ᵖ i)) v'
    let slot := fun j s i => lt j m ⋏ (someSmall fun t => someSmall fun u => someSmall fun v' =>
      record j t u v' ⋏ (((s ≐ z) ⋏ ((t ≐ one) ⋎ (t ≐ two) ⋎ (t ≐ three)) ⋏ (u ≐ i)) ⋎
                         ((s ≐ one) ⋏ ((t ≐ two) ⋎ (t ≐ three)) ⋏ (v' ≐ i))))
    andList [ lt v top, two ≼ w, one ≼ m, w +ᵖ d ≐ l, l ≐ (w +ᵖ two) +ᵖ ((one +ᵖ (three *ᵖ m)) *ᵖ w),
      allSmall (fun i => lt i w ⟶ bit input i), neg (bit input w), field z m,
      allSmall (fun i => lt i m ⟶ someSmall fun t => someSmall fun u => someSmall fun v' =>
        record i t u v' ⋏ (((t ≐ z) ⋏ lt u m ⋏ (v' ≐ z)) ⋎ ((t ≐ one) ⋏ lt u i ⋏ (v' ≐ z)) ⋎
          (((t ≐ two) ⋎ (t ≐ three)) ⋏ lt u i ⋏ lt v' i))),
      allSmall (fun i => lt i m ⟶
        ((lt (S i) m ⟶ someSmall fun j => someSmall fun s => slot j s i ⋏
          allSmall fun k => allSmall fun t => slot k t i ⟶ ((k ≐ j) ⋏ (t ≐ s))) ⋏
         ((S i ≐ m) ⟶ allSmall fun j => allSmall fun s => neg (slot j s i)))),
      e +ᵖ m ≐ l, lt a (top ⋙ e),
      allSmall (fun i => lt i m ⟶ allSmall fun t => allSmall fun u => allSmall fun v' =>
        record i t u v' ⟶ andList [
          (t ≐ z) ⟶ (bit v i ⟷ bit a u), (t ≐ one) ⟶ (bit v i ⟷ neg (bit v u)),
          (t ≐ two) ⟶ (bit v i ⟷ (bit v u ⋏ bit v v')), (t ≐ three) ⟶ (bit v i ⟷ (bit v u ⋎ bit v v')) ]),
      someSmall (fun r => (S r ≐ m) ⋏ bit v r) ]

def search (g : Sym 1) : FirstOrderProof.Formula Sym := (all fun input => all fun a =>
  sat input a ⟶ sat input (.app g (fun _ => input))) 0
end Proof
end PV

def TCS1098 : Prop := ∀ g : PV.Sym 1, ¬ FirstOrderProof.Derives PV.Proof.Axiom [] (PV.Proof.search g)
end Atlas500.GroupC
end


/-- The TCS-6649 predicate from this collection of definitions. -/
noncomputable def TCS500_C_ArithmeticLogic := @Atlas500.GroupC.TCS6649


