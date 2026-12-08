-- Prove2me | Definitions.hex_37.hex_3c.Def_TCS500_D_Logic
-- name    : TCS500_D_Logic
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:26.416935+00:00
-- url     : https://prove2.me/theorems/373ce4df-6e97-519f-808e-893d56ada495
-- title:
--   TCS500 · Finite relations, databases and description logic
-- statement:
--   Defines finite relational structures, database queries, and semantics and decision problems for description logic.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0441, TCS-0482, TCS-0492, TCS-1807, TCS-3678, TCS-6635, TCS-6636, TCS-6675, TCS-6680, TCS-6748, TCS-7512, TCS-7513.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/DescriptionLogic.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Relational.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Databases.lean

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupD/DescriptionLogic.lean -/
section
namespace TCS500.Full.D
namespace DL
noncomputable section
open scoped Classical
inductive Role where | pos (i : Nat) | inv (i : Nat) | all deriving DecidableEq
def Role.rev : Role → Role | .pos i => .inv i | .inv i => .pos i | .all => .all
def Role.bits : Role → Bits | .pos i => [false]++code i | .inv i => [true,false]++code i | .all => [true,true]
abbrev Hierarchy := List (List Role × Nat)
def regular (H : Hierarchy) := ∃ P : Role → Role → Prop, (∀ r, ¬P r r) ∧
  (∀ a b c, P a b → P b c → P a c) ∧ (∀ r s, P r s ↔ P r.rev s) ∧
  ∀ e ∈ H, let r := Role.pos e.2
           .all ∉ e.1 ∧ (e.1=[r,r] ∨ e.1=[r.rev] ∨ ∃ v : List Role, v≠[] ∧
             (∀ s ∈ v, P s r) ∧ (e.1=v ∨ e.1=r::v ∨ e.1=v++[r]))
def simpleRole (H : Hierarchy) (r : Role) := ∃ N : Set Role, r ∉ N ∧
  (∀ e ∈ H, 2≤e.1.length → Role.pos e.2 ∈ N) ∧ (∀ q ∈ N, q.rev ∈ N) ∧
  ∀ e ∈ H, ∀ s, e.1=[s] → (s ∈ N → Role.pos e.2 ∈ N) ∧ (s.rev ∈ N → Role.inv e.2 ∈ N)
inductive Concept where
  | name (a : Nat) | nom (a : Nat) | top | bot | neg (c : Concept)
  | conj (a b : Concept) | disj (a b : Concept)
  | someR (r : Role) (c : Concept) | allR (r : Role) (c : Concept)
  | lower (k : Nat) (r : Role) (c : Concept) | upper (k : Nat) (r : Role) (c : Concept)
  | selfR (r : Role)
def Concept.legal (H : Hierarchy) : Concept → Prop
  | .neg c | .someR _ c | .allR _ c => c.legal H
  | .conj a b | .disj a b => a.legal H ∧ b.legal H
  | .lower _ r c | .upper _ r c => simpleRole H r ∧ c.legal H
  | .selfR r => simpleRole H r | _ => True
def Concept.bits : Concept → Bits
  | .name a => code 0++code a | .nom a => code 1++code a | .top => code 2 | .bot => code 3
  | .neg c => code 4++c.bits | .conj a b => code 5++a.bits++b.bits | .disj a b => code 6++a.bits++b.bits
  | .someR r c => code 7++r.bits++c.bits | .allR r c => code 8++r.bits++c.bits
  | .lower k r c => code 9++code k++r.bits++c.bits | .upper k r c => code 10++code k++r.bits++c.bits
  | .selfR r => code 11++r.bits
structure Interpretation (U : Type) where
  ordinary : Nat → U → Prop
  nominal : Nat → U
  named : Nat → U
  relation : Nat → U → U → Prop
def Role.eval {U} (I : Interpretation U) : Role → U → U → Prop
  | .pos i,a,b => I.relation i a b | .inv i,a,b => I.relation i b a | .all,_,_ => True
def atLeast {U : Type} (k : Nat) (P : U → Prop) := ∃ f : Fin k → U, Function.Injective f ∧ ∀ i, P (f i)
def Concept.eval {U} (I : Interpretation U) : Concept → U → Prop
  | .name a,x => I.ordinary a x | .nom a,x => I.nominal a=x | .top,_ => True | .bot,_ => False
  | .neg c,x => ¬c.eval I x | .conj a b,x => a.eval I x ∧ b.eval I x | .disj a b,x => a.eval I x ∨ b.eval I x
  | .someR r c,x => ∃ y, r.eval I x y ∧ c.eval I y
  | .allR r c,x => ∀ y, r.eval I x y → c.eval I y
  | .lower k r c,x => atLeast k (fun y => r.eval I x y ∧ c.eval I y)
  | .upper k r c,x => ¬atLeast (k+1) (fun y => r.eval I x y ∧ c.eval I y)
  | .selfR r,x => r.eval I x x
inductive Assert where
  | reflR (r : Role) | irr (r : Role) | asym (r : Role) | disjoint (r s : Role)
  | incl (a b : Concept) | atName (c : Concept) (a : Nat)
  | pair (truth : Bool) (r : Role) (a b : Nat) | unequal (a b : Nat)
def Assert.legal (H : Hierarchy) : Assert → Prop
  | .reflR r => r≠.all | .irr r | .asym r => r≠.all ∧ simpleRole H r
  | .disjoint r s => r≠.all ∧ s≠.all ∧ simpleRole H r ∧ simpleRole H s
  | .incl a b => a.legal H ∧ b.legal H | .atName c _ => c.legal H | _ => True
def Assert.bits : Assert → Bits
  | .reflR r => code 0++r.bits | .irr r => code 1++r.bits | .asym r => code 2++r.bits
  | .disjoint r s => code 3++r.bits++s.bits | .incl a b => code 4++a.bits++b.bits
  | .atName c a => code 5++c.bits++code a | .pair b r i j => code 6++[b]++r.bits++code i++code j
  | .unequal i j => code 7++code i++code j
def Assert.eval {U} (I : Interpretation U) : Assert → Prop
  | .reflR r => ∀ x, r.eval I x x | .irr r => ∀ x, ¬r.eval I x x
  | .asym r => ∀ x y, r.eval I x y → ¬r.eval I y x | .disjoint r s => ∀ x y, r.eval I x y → ¬s.eval I x y
  | .incl a b => ∀ x, a.eval I x → b.eval I x | .atName c a => c.eval I (I.named a)
  | .pair b r i j => (b=true ↔ r.eval I (I.named i) (I.named j)) | .unequal i j => I.named i≠I.named j
def rolePath {U} (I : Interpretation U) : List Role → U → U → Prop
  | [],x,y => x=y | r::rs,x,y => ∃ z, r.eval I x z ∧ rolePath I rs z y
abbrev Term (k : Nat) := Fin k ⊕ Nat
inductive QAtom (k : Nat) where
  | unary (nom : Bool) (name : Nat) (v : Term k)
  | binary (role : Option Nat) (v w : Term k)
def termBits {k} : Term k → Bits | .inl i => false::code i.val | .inr j => true::code j
def QAtom.bits {k} : QAtom k → Bits
  | .unary b n v => [false,b]++code n++termBits v
  | .binary r v w => [true]++code (r.elim 0 Nat.succ)++termBits v++termBits w
def QAtom.eval {U k} (I : Interpretation U) (assign : Fin k → U) (q : QAtom k) :=
  let v := Sum.elim assign I.named
  match q with
  | .unary nom n x => if nom then v x=I.nominal n else I.ordinary n (v x)
  | .binary none _ _ => True | .binary (some r) x y => I.relation r (v x) (v y)
def entails (H : Hierarchy) (facts : List Assert) {k} (q : List (QAtom k)) := ∀ (U : Type) (I : Interpretation U),
  Nonempty U → (∀ e ∈ H, ∀ x y, rolePath I e.1 x y → I.relation e.2 x y) →
  (∀ a ∈ facts, a.eval I) → ∃ assign, ∀ a ∈ q, a.eval I assign
end
end DL
def descriptionEntailment := decidableTM fun x => ∃ (H : DL.Hierarchy) (facts : List DL.Assert) (k : Nat) (q : List (DL.QAtom k)),
  x=seqCode (fun a => seqCode DL.Role.bits a.1 ++ code a.2) H ++ seqCode DL.Assert.bits facts ++ code k ++ seqCode DL.QAtom.bits q ∧
  DL.regular H ∧ (∀ a ∈ facts, a.legal H) ∧ DL.entails H facts q
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Relational.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators
abbrev Lang := Bits → Prop

def isNP (L : Lang) := ∃ (v : Machine) (C k D d : Nat), ∀ x : Bits,
  L x ↔ ∃ w : Bits, w.length ≤ D*(x.length+1)^d ∧
    ∃ y, detRun v (seqCode (fun b => [b]) x ++ w) (C*(x.length+w.length+1)^k)=some (true,y)

def reduces (L yes no : Lang) := ∃ (m : Machine) (C d : Nat), ∀ x, ∃ y,
  detRun m x (C*(x.length+1)^d)=some (true,y) ∧ (L x → yes y) ∧ (¬L x → no y)

def hard (yes no : Lang) := ∀ L, isNP L → reduces L yes no

def promiseP (yes no : Lang) := ∃ L, inP L ∧ ∀ x, (yes x → L x) ∧ (no x → ¬L x)

abbrev Sig := List Nat
abbrev Tuple (σ : Sig) (i : Fin σ.length) (U : Type) := Fin (σ.get i) → U
abbrev Rel (σ : Sig) (U : Type) := (i : Fin σ.length) → Tuple σ i U → Prop

def preserves {σ U V} (A : Rel σ U) (B : Rel σ V) (h : U → V) := ∀ i t, A i t → B i (h ∘ t)

structure Instance (σ : Sig) where
  n : Nat
  rows : (i : Fin σ.length) → List (Tuple σ i (Fin n))

def Instance.interp {σ} (X : Instance σ) : Rel σ (Fin X.n) := fun i t => t ∈ X.rows i

def unary (n : Nat) := List.replicate n true ++ [false]

def Instance.bits {σ} (X : Instance σ) := unary X.n ++ (allFin (fun i => unary (X.rows i).length ++
  (X.rows i).flatMap (fun t => (allFin (fun j => binWidth (X.n.log2+1) (t j).val)).flatten))).flatten

def csp {σ U} (T : Rel σ U) : Lang := fun x => ∃ X : Instance σ, X.bits=x ∧ ∃ h, preserves X.interp T h

def pcspDichotomy : Prop := ∀ σ : Sig, (∀ r ∈ σ, 0 < r) → ∀ a b : Nat, 0 < a → 0 < b →
  ∀ (A : Rel σ (Fin a)) (B : Rel σ (Fin b)), (∃ h, preserves A B h) →
  let no := fun x => ∃ X : Instance σ, X.bits=x ∧ ¬∃ h, preserves X.interp B h
  promiseP (csp A) no ∨ hard (csp A) no

def pcspSearch : Prop := ∀ σ : Sig, (∀ r ∈ σ, 0 < r) → ∀ a b : Nat, 0<a → 0<b →
  ∀ (A : Rel σ (Fin a)) (B : Rel σ (Fin b)), (∃ h, preserves A B h) →
  promiseP (csp A) (fun x => ∃ X : Instance σ, X.bits=x ∧ ¬∃ h, preserves X.interp B h) →
  polySearch (csp A) (fun x y => ∀ X : Instance σ, X.bits=x → ∃ h, preserves X.interp B h ∧
    y=(allFin (fun i => binWidth (b.log2+1) (h i).val)).flatten)

def restrictedCsp : Prop := (∃ L, isNP L ∧ ¬inP L) → ∀ σ : Sig, (∀ r ∈ σ, 0<r) → ∀ a : Nat,
  ∀ (A : Rel σ (Fin a)) (U : Type) (B : Rel σ U), decidableTM (csp B) →
  let completion := fun S : Lang => decidableTM S ∧ ∀ x, csp B x → (S x ↔ csp A x)
  (∃ S, completion S ∧ inP S) ∨ ∀ S, completion S → hard S (fun x => ¬S x)

structure Atom (σ : Sig) (X : Type) where
  symbol : Fin σ.length
  arguments : Tuple σ symbol X

def holds {σ X V} (db : Rel σ V) (assign : X → V) (a : Atom σ X) := db a.symbol (assign ∘ a.arguments)

def indicatorValue (statement : Prop) : ℝ := by
  classical exact if statement then 1 else 0

def linearConstraints (classify : (σ : Sig) → (d : Nat) → Rel σ (Fin d) → ℝ) : Prop :=
  ∀ σ : Sig, (∀ r ∈ σ, 0<r) → ∀ d : Nat, 0<d → ∀ Γ : Rel σ (Fin d),
  let compressible := ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ∀ φ : List (Atom σ (Fin n)), ∃ ψ : List (Atom σ (Fin n)),
    ψ.Sublist φ ∧ ψ.length ≤ C*n ∧ ∀ v : Fin n → Fin d, (∀ a ∈ φ, holds Γ v a) ↔ (∀ a ∈ ψ, holds Γ v a)
  |classify σ d Γ - indicatorValue compressible| ≤ 1/100

/-- A finite system written as a sum of monomials with coefficients. -/
def stableRounds : Prop := ∃ C : Nat, 1 ≤ C ∧ ∀ p n : Nat, 0<n → ∀ (S : Type) [CommSemiring S],
  (∀ s : S, ∑ j ∈ Finset.range (p+1), s^j = ∑ j ∈ Finset.range (p+2), s^j) →
  ∀ F : Fin n → List (S × (Fin n → Nat)),
  let step := fun (v : Fin n → S) (i : Fin n) => ((F i).map (fun t => t.1 * ∏ j, (v j)^(t.2 j))).sum
  ∃ t : Nat, t ≤ C*(p+1)*n ∧ step^[t+1] (fun _ => 0) = step^[t] (fun _ => 0)

end
end TCS500.Full.D
end


/- Source: Atlas500/GroupD/Databases.lean -/
section
namespace TCS500.Full.D
noncomputable section
open scoped BigOperators

def atomBits {σ V} (encode : V → Bits) (a : Atom σ V) := code a.symbol.val ++ (allFin (fun i => encode (a.arguments i))).flatten

def used {σ n} (atoms : List (Atom σ (Fin n))) := ∀ i, ∃ a ∈ atoms, ∃ j, a.arguments j=i

structure BoolCQ (σ : Sig) where
  vars : Nat
  body : List (Atom σ (Fin vars))
  hasAtom : body ≠ []
  safe : used body

def BoolCQ.eval {σ V} (q : BoolCQ σ) (db : Rel σ V) := ∃ v : Fin q.vars → V, ∀ a ∈ q.body, holds db v a

abbrev Rows (σ : Sig) := (i : Fin σ.length) → List (Tuple σ i Bits)
def rowsBits {σ} (db : Rows σ) := (allFin (fun i => seqCode (fun t => (allFin (fun j => unary (t j).length ++ t j)).flatten) (db i))).flatten

structure ConstCQ (σ : Sig) where
  vars : Nat
  body : List (Atom σ (Fin vars ⊕ Bits))
  hasAtom : body ≠ []
  safe : ∀ i : Fin vars, ∃ a ∈ body, ∃ j, a.arguments j=Sum.inl i
def ConstCQ.eval {σ} (q : ConstCQ σ) (db : Rel σ Bits) := ∃ v : Fin q.vars → Bits,
  ∀ a ∈ q.body, holds db (Sum.elim v id) a

def keyDichotomy : Prop := ∀ σ : Sig, (∀ r ∈ σ, 0 < r) → ∀ keys : (i : Fin σ.length) → Finset (Fin (σ.get i)),
  (∀ i, (keys i).Nonempty) → ∀ q : ConstCQ σ,
  let ok := fun (rel : Rel σ Bits) => ∀ i a b, rel i a → rel i b → (∀ j ∈ keys i, a j=b j) → a=b
  let sub := fun (a b : Rel σ Bits) => ∀ i t, a i t → b i t
  let l := fun x => ∃ db : Rows σ, (∀ i, (db i).Nodup) ∧ rowsBits db=x ∧
    ∀ rep : Rel σ Bits, sub rep (fun i t => t ∈ db i) → ok rep →
      (∀ s, sub rep s → sub s (fun i t => t ∈ db i) → ok s → sub s rep) → q.eval rep
  inP l ∨ (isNP (fun x => ¬l x) ∧ hard (fun x => ¬l x) l)

def resilience : Prop := ∀ σ : Sig, (∀ r ∈ σ, 0 < r) → ∀ qs : List (BoolCQ σ),
  let l := fun x => ∃ (db : Rows σ) (k : Nat), x=code k ++ rowsBits db ∧ ∃ sub : Rows σ,
    (∀ i, (sub i).Sublist (db i)) ∧ (∑ i, ((db i).length-(sub i).length)) ≤ k ∧
    ∀ q ∈ qs, ¬q.eval (fun i t => t ∈ sub i)
  inP l ∨ (isNP l ∧ hard l (fun x => ¬l x))

structure BagCQ (σ : Sig) (c r : Nat) where
  vars : Nat
  body : List (Atom σ (Fin vars ⊕ Fin c))
  head : Fin r → Fin vars
  safe : ∀ v, ∃ a ∈ body, ∃ j, a.arguments j=Sum.inl v

def BagCQ.bits {σ c r} (q : BagCQ σ c r) := code q.vars ++ seqCode (atomBits (fun v => match v with
  | .inl i => false :: code i.val | .inr i => true :: code i.val)) q.body ++ (allFin (fun i => code (q.head i).val)).flatten

def BagCQ.eval {σ c r d} (q : BagCQ σ c r) (const : Fin c → Fin d) (out : Fin r → Fin d)
    (db : (i : Fin σ.length) → Tuple σ i (Fin d) → Nat) : Nat := by
  classical exact ∑ a : Fin q.vars → Fin d, if a ∘ q.head = out then
    (q.body.map (fun t => db t.symbol ((Sum.elim a const) ∘ t.arguments))).prod else 0

def bagContainment : Prop := decidableTM fun x => ∃ (σ : Sig) (c r : Nat) (a b : BagCQ σ c r),
  x=seqCode code σ ++ code c ++ code r ++ a.bits ++ b.bits ∧ ∀ d (h : Fin c → Fin d), Function.Injective h →
  ∀ z db, a.eval h z db ≤ b.eval h z db

def coreSiggers : Prop :=
  let valid := fun (σ : Sig) (X : Instance σ) => 0 < X.n ∧ ∀ f, preserves X.interp X.interp f → Function.Bijective f
  let admits := fun (σ : Sig) (X : Instance σ) => ∃ s : Fin X.n → Fin X.n → Fin X.n → Fin X.n → Fin X.n,
    (∀ a, s a a a a=a) ∧ (∀ r a e, s r a r e=s a r e a) ∧ ∀ i a b c d, X.interp i a → X.interp i b →
      X.interp i c → X.interp i d → X.interp i (fun j => s (a j) (b j) (c j) (d j))
  let side := fun b x => ∃ (σ : Sig) (X : Instance σ), seqCode code σ ++ X.bits=x ∧ valid σ X ∧ (b=true ↔ admits σ X)
  promiseP (side true) (side false)

def holant (classify : (σ : Sig) → Rel σ Bool → ℝ) : Prop := (∃ L, isNP L ∧ ¬inP L) →
  ∀ σ : Sig, (∀ r ∈ σ, 0<r) → ∀ T : Rel σ Bool,
  let tractable := inP (fun x =>
    ∃ (E : Nat) (vs : List (Atom σ (Fin E))) (ends : Fin E → Fin vs.length × Fin vs.length),
      x = unary vs.length ++ unary E ++ (allFin (fun e => code (ends e).1.val ++ code (ends e).2.val)).flatten
        ++ seqCode (atomBits (fun i => code i.val)) vs ∧
      (∀ e, (ends e).1 ≠ (ends e).2 ∧ ∀ i : Fin vs.length,
        ((∃ j, (vs.get i).arguments j=e) ↔ i=(ends e).1 ∨ i=(ends e).2)) ∧
      (∀ a ∈ vs, Function.Injective a.arguments) ∧
      ∃ a : Fin E → Bool, ∀ t ∈ vs, holds T a t)
  |classify σ T - indicatorValue tractable| ≤ 1/100

inductive FO (σ : Sig) : Nat → Type where
  | eq {n} (a b : Fin n) : FO σ n
  | atom {n} (a : Atom σ (Fin n)) : FO σ n
  | neg {n} (f : FO σ n) : FO σ n
  | conj {n} (f g : FO σ n) : FO σ n
  | ex {n} (f : FO σ (n+1)) : FO σ n

def FO.eval {σ U} (A : Rel σ U) : {n : Nat} → FO σ n → (Fin n → U) → Prop
  | _, .eq a b, v => v a = v b
  | _, .atom a, v => holds A v a
  | _, .neg f, v => ¬f.eval A v
  | _, .conj f g, v => f.eval A v ∧ g.eval A v
  | _, .ex f, v => ∃ u, f.eval A (Fin.cases u v)

def emb {σ U V} (A : Rel σ U) (B : Rel σ V) (f : U → V) := Function.Injective f ∧ ∀ i t, A i t ↔ B i (f ∘ t)

def bodirskyPinsker : Prop := ∀ (σ : Sig) (U : Type) (A : Rel σ U), (∃ f : U → Nat, Function.Injective f) →
  (∀ X : Instance σ, ∀ f g : Fin X.n → U, emb X.interp A f → emb X.interp A g →
    ∃ e : U ≃ U, emb A A e ∧ e ∘ f=g) →
  (∃ forbidden : List (Instance σ), ∀ X : Instance σ, (∃ f, emb X.interp A f) ↔ ∀ F ∈ forbidden, ¬∃ h, emb F.interp X.interp h) →
  ∀ τ : Sig, (∀ r ∈ σ, 0<r) → (∀ r ∈ τ, 0<r) → ∀ definitions : (i : Fin τ.length) → FO σ (τ.get i),
  let lang := csp (fun i t => (definitions i).eval A t)
  inP lang ∨ (isNP lang ∧ hard lang (fun x => ¬lang x))

end
end TCS500.Full.D
end


/-- The TCS-6635 predicate from this collection of definitions. -/
noncomputable def TCS500_D_Logic := @TCS500.Full.D.pcspDichotomy


