-- Prove2me | Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers
-- name    : TCS500_A_Transducers
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:55.324484+00:00
-- url     : https://prove2.me/theorems/f6e00219-a347-5d24-81e4-adb70d67f6aa
-- title:
--   TCS500 · Transducers, semantics and language problems
-- statement:
--   Defines finite transducers and semantic models, their language predicates and shared encodings.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0138, TCS-2243, TCS-3416, TCS-6563, TCS-6570, TCS-6582, TCS-6583, TCS-6678, TCS-7195, TCS-7337, TCS-7412, TCS-7428.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Transducers.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Models.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Languages.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Shared.lean

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams
import Mathlib.Data.ENNReal.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.ScottContinuity

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupA/Transducers.lean -/
section
namespace AtlasA
inductive Ranked where | node (label : Nat) (kids : List Ranked)
inductive Ranked.ok (r : List Nat) : Ranked → Prop where
  | node {a ts} : r[a]?=some ts.length → (∀ t ∈ ts, Ranked.ok r t) → Ranked.ok r (.node a ts)
inductive Macro where | par (j : Nat) | cons (a : Nat) (args : List Macro) | call (q child : Nat) (args : List Macro)
def Macro.code : Macro → Bits
  | .par j => codeNat 0 ++ codeNat j
  | .cons a es => codeNat 1 ++ codeNat a ++ codeNat es.length ++ (es.map Macro.code).flatten
  | .call q i es => codeNat 2 ++ [q,i,es.length].flatMap codeNat ++ (es.map Macro.code).flatten
inductive Macro.legal (out ports : List Nat) (children params : Nat) : Macro → Prop where
  | par {j} : j<params → Macro.legal out ports children params (.par j)
  | cons {a xs} : out[a]?=some xs.length → (∀ x ∈ xs, Macro.legal out ports children params x) →
    Macro.legal out ports children params (.cons a xs)
  | call {q i xs} : ports[q]?=some xs.length → i<children → (∀ x ∈ xs, Macro.legal out ports children params x) →
    Macro.legal out ports children params (.call q i xs)
structure MTT (src dst : List Nat) where
  ports : List Nat
  start : Fin ports.length
  root : ports[start]=0
  rules : Fin ports.length → Fin src.length → Option Macro
  valid : ∀ q a e, rules q a=some e → e.legal dst ports src[a] ports[q]
def MTT.code {src dst} (A : MTT src dst) := tuple [natListCode src,natListCode dst,natListCode A.ports,codeNat A.start.val,
  (List.ofFn fun q => (List.ofFn fun a => (A.rules q a).elim [false] (fun e => true::e.code)).flatten).flatten]
def MTT.applyRule {src dst} (A : MTT src dst) (q : Nat) (t : Ranked) :=
  match t with | .node a ts => if h : q<A.ports.length ∧ a<src.length then
    (A.rules ⟨_,h.1⟩ ⟨_,h.2⟩).map fun e => (ts,e) else none
def MTT.eval {src dst} (A : MTT src dst) : Nat → List Ranked → List Ranked → Macro → Option Ranked
  | 0,_,_,_ => none
  | f+1,ts,env,e => match e with
    | .par j => env[j]?
    | .cons a xs => (xs.mapM (A.eval f ts env)).map (.node a)
    | .call q i xs => do
      let us ← xs.mapM (A.eval f ts env)
      let t ← ts[i]?
      let (kids,rule) ← A.applyRule q t
      A.eval f kids us rule
def MTT.result {src dst} (A : MTT src dst) (t u : Ranked) := ∃ ts e fuel, A.applyRule A.start.val t=some (ts,e) ∧ A.eval fuel ts [] e=some u
def TCS6563 := Recursive fun x => ∃ (src dst : List Nat) (A B : MTT src dst), x=pair A.code B.code ∧
  ∀ t, Ranked.ok src t → ∀ u, A.result t u ↔ B.result t u

inductive Sty where | base | arr (a b : Sty) deriving DecidableEq
def Sty.args : Sty → List Sty | .base => [] | .arr a b => a::b.args
def Sty.code : Sty → Bits | .base => [false] | .arr a b => true::(a.code++b.code)
inductive SExpr where | var (i : Nat) | nonterm (q : Nat) | con (a : Nat) | app (u v : SExpr)
def SExpr.code : SExpr → Bits
  | .var i => [false,false]++codeNat i | .nonterm q => [false,true]++codeNat q
  | .con a => [true,false]++codeNat a | .app u v => [true,true]++u.code++v.code
def SExpr.ty (src : List Nat) (types context : List Sty) : SExpr → Option Sty
  | .var i => context[i]? | .nonterm q => types[q]?
  | .con a => src[a]?.map fun n => (List.replicate n Sty.base).foldr Sty.arr Sty.base
  | .app u v => do let (.arr a b) ← u.ty src types context | none
                    let c ← v.ty src types context
                    if c=a then some b else none
def SExpr.subs (args : List SExpr) : SExpr → SExpr
  | .var i => args.getD i (.var i) | .app u v => .app (u.subs args) (v.subs args) | e => e
structure Scheme (src : List Nat) where
  types : List Sty
  start : Fin types.length
  ground : types[start]=.base
  rule : Fin types.length → SExpr
  typed : ∀ q, (rule q).ty src types types[q].args=some .base
def Scheme.code {src} (G : Scheme src) := tuple [natListCode src,tuple (G.types.map Sty.code),codeNat G.start.val,
  tuple (List.ofFn fun q => (G.rule q).code)]
def Scheme.step {src} (G : Scheme src) (a b : SExpr) := ∃ (q : Fin G.types.length) (args : List SExpr),
  args.length=G.types[q].args.length ∧ a=args.foldl SExpr.app (.nonterm q.val) ∧ b=(G.rule q).subs args
def Scheme.expose {src} (G : Scheme src) (e : SExpr) (a : Nat) (ts : List SExpr) :=
  src[a]?=some ts.length ∧ Relation.ReflTransGen G.step e (ts.foldl SExpr.app (.con a))
def Scheme.visible {src} (G : Scheme src) : SExpr → List Nat → Nat → Prop
  | e,[],a => ∃ ts, G.expose e a ts
  | e,i::is,a => ∃ b ts u, G.expose e b ts ∧ ts[i]?=some u ∧ G.visible u is a
def TCS6582 := Recursive fun x => ∃ (src : List Nat) (G H : Scheme src), x=pair G.code H.code ∧
  ∀ path a, G.visible (.nonterm G.start.val) path a ↔ H.visible (.nonterm H.start.val) path a

inductive BTree (α : Type) where | leaf (v : α) | fork (v : α) (l r : BTree α)
def blankR {α β} : BTree α → BTree (Option α × Option β)
  | .leaf v => .leaf (some v,none) | .fork v l r => .fork (some v,none) (blankR l) (blankR r)
def blankL {α β} : BTree β → BTree (Option α × Option β)
  | .leaf v => .leaf (none,some v) | .fork v l r => .fork (none,some v) (blankL l) (blankL r)
def convol {α β} : BTree α → BTree β → BTree (Option α × Option β)
  | .leaf u,.leaf v => .leaf (u,v)
  | .leaf u,.fork v l r => .fork (u,v) (blankL l) (blankL r)
  | .fork u l r,.leaf v => .fork (u,v) (blankR l) (blankR r)
  | .fork u l r,.fork v l' r' => .fork (u,v) (convol l l') (convol r r')
structure BottomUp (α : Type) (n : Nat) where
  leaf : α → Fin n → Bool
  fork : α → Fin n → Fin n → Fin n → Bool
  final : Fin n → Bool
def BottomUp.run {α n} (A : BottomUp α n) : BTree α → Fin n → Prop
  | .leaf a,q => A.leaf a q=true | .fork a l r,q => ∃ u v, A.fork a u v q=true ∧ A.run l u ∧ A.run r v
def BottomUp.accept {α n} (A : BottomUp α n) (t : BTree α) := ∃ q, A.final q=true ∧ A.run t q
def BottomUp.code {α n} (A : BottomUp α n) (alph : List α) := codeNat n ++ List.ofFn A.final ++ (alph.flatMap fun a =>
  List.ofFn (A.leaf a) ++ (List.ofFn fun i => (List.ofFn fun j => List.ofFn (A.fork a i j)).flatten).flatten)
structure Presentation (a : Nat) where
  n : Nat
  m : Nat
  domain : BottomUp (Fin a) n
  order : BottomUp (Option (Fin a) × Option (Fin a)) m
def Presentation.code {a} (A : Presentation a) :=
  let letters := none::(List.finRange a).map some
  codeNat a ++ pair (A.domain.code (List.finRange a)) (A.order.code (letters.flatMap fun i => letters.map (i,·)))
def Presentation.D {a} (A : Presentation a) := {t : BTree (Fin a) // A.domain.accept t}
def Presentation.lt {a} (A : Presentation a) (x y : A.D) := A.order.accept (convol x.val y.val)
def Presentation.well {a} (A : Presentation a) := (∀ x, ¬A.lt x x) ∧ (∀ x y z, A.lt x y → A.lt y z → A.lt x z) ∧
  (∀ x y, x≠y → A.lt x y ∨ A.lt y x) ∧ ∀ S : Set A.D, S.Nonempty → ∃ x ∈ S, ∀ y ∈ S, ¬ A.lt y x
def TCS7412 := ∃ (M : TM), Deterministic M ∧ ∀ (a b : Nat) (A : Presentation a) (B : Presentation b), A.well → B.well →
  ∃ t r, M.exec (pair A.code B.code) (fun _=>false) t (initial M)=some r ∧
    (r.yes=true ↔ ∃ f : A.D ≃ B.D, ∀ x y, A.lt x y ↔ B.lt (f x) (f y))
end AtlasA
end


/- Source: Atlas500/GroupA/Models.lean -/
section
namespace AtlasA
def compNat (f : Nat → Nat) := ∃ F, Computed F ∧ ∀ n, F (bin n)=bin (f n)
abbrev RelStruct (s : List Nat) (n : Nat) := (i : Fin s.length) → (Fin s[i] → Fin n) → Bool
def allTuples (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]] | k+1 => (List.finRange n).flatMap fun i => (allTuples n k).map (i::·)
def structCode {s n} (A : RelStruct s n) := unaryNat n ++ (List.ofFn fun i : Fin s.length =>
  (allTuples n s[i]).map fun xs => if h : xs.length=s[i] then A i (fun j => xs[j.val]'(by omega)) else false).flatten
def relIso {s n} (A B : RelStruct s n) := ∃ f : Equiv.Perm (Fin n), ∀ i v, A i v=B i (fun j => f (v j))
def invariant (s : List Nat) (L : Lang) := ∀ (n : Nat) (A B : RelStruct s n), 0<n → relIso A B → (L (structCode A) ↔ L (structCode B))
/-- The fixed evaluator specializes on the sentence. A computable clock supplies its size-dependent polynomial. -/
def TCS7195 := ∃ (syntaxOK : Lang) (meaning : List Nat → Bits → Lang) (M : TM) (clock : Bits → Bits),
  Recursive syntaxOK ∧ Deterministic M ∧ Computed clock ∧ ∀ s : List Nat, (∀ k ∈ s, 0<k) →
  (∀ φ, syntaxOK (pair (natListCode s) φ) → invariant s (meaning s φ) ∧
    ∃ c d : Nat, clock (pair (natListCode s) φ)=pair (bin c) (bin d) ∧
    ∀ (n : Nat) (A : RelStruct s n), 0<n → ∃ r, M.exec (tuple [natListCode s,φ,structCode A]) (fun _=>false)
      (poly c d (structCode A).length) (initial M)=some r ∧ (r.yes=true ↔ meaning s φ (structCode A))) ∧
  ∀ L, P L → invariant s L → ∃ φ, syntaxOK (pair (natListCode s) φ) ∧
    ∀ (n : Nat) (A : RelStruct s n), 0<n → (meaning s φ (structCode A) ↔ L (structCode A))

def queryOK (expanded : Bool) (a : RAtom) := match a with
  | .eq .. => True | .rel 0 xs => xs.length=2 | .rel (_+1) xs => expanded=true ∧ xs.length=1
/-- The six three-bit prefix tags and the U(i) fields of the card.
Ill-formed atoms never occur in the quantified well-scoped query syntax. -/
def qcode : Fml RAtom → Bits
  | .atom (.eq i j) => [false,false,false] ++ ucode i ++ ucode j
  | .atom (.rel 0 [i,j]) => [false,false,true] ++ ucode i ++ ucode j
  | .neg p => [false,true,false] ++ qcode p
  | .both p q => [false,true,true] ++ qcode p ++ qcode q
  | .ex i p => [true,false,false] ++ ucode i ++ qcode p
  | .atom (.rel (j+1) [i]) => [true,false,true] ++ ucode j ++ ucode i
  | .atom (.rel _ _) => [true,true,true]
def upperGraphCode {n} (g : Graph n) := ucode n ++ (List.finRange n).flatMap fun i =>
  ((List.finRange n).filter (i<·)).map (g i)
def graphTruth {n} (g : Graph n) (colors : Nat → Fin n → Prop) : Fml RAtom → (Nat → Option (Fin n)) → Prop
  | .atom (.eq i j),v => ∃ a, v i=some a ∧ v j=some a
  | .atom (.rel 0 [i,j]),v => ∃ a b, v i=some a ∧ v j=some b ∧ g a b=true
  | .atom (.rel (k+1) [i]),v => ∃ a, v i=some a ∧ colors k a
  | .atom _,_ => False | .neg p,v => ¬graphTruth g colors p v
  | .both p q,v => graphTruth g colors p v ∧ graphTruth g colors q v
  | .ex i p,v => ∃ a, graphTruth g colors p (Function.update v i (some a))
abbrev PSVertex (k : Nat) := Fin k ⊕ Finset (Fin k)
def psEdge {k} : PSVertex k → PSVertex k → Prop | .inl i,.inr S | .inr S,.inl i => i ∈ S | _,_ => False
def transduces {n} (g : Graph n) (p : Fml RAtom) (k : Nat) :=
  ∃ (h : Nat → Fin n → Prop) (f : PSVertex k → Fin n), Function.Injective f ∧ ∀ i j,
    let arc:=fun u v => graphTruth g h p (fun l => if l=0 then some (f u) else if l=1 then some (f v) else none)
    psEdge i j ↔ i≠j ∧ (arc i j ∨ arc j i)
def TCS6678 := ∀ C : (n : Nat) → Graph n → Prop,
  (∀ n g, C n g → simple g) → (∀ n m g h, C m h → (∃ e, induced e g h) → C n g) →
  (∃ b : Nat→Nat, compNat b ∧ (∀ i, 1≤b i) ∧ ∀ (p : Fml RAtom), p.scoped RAtom.vars [0,1] →
    p.all (queryOK true) (fun _=>True) → ∀ n g, C n g → ¬transduces g p (b (qcode p).length)) →
  ∃ (M : TM) (f : Nat → Nat) (d : Nat), Deterministic M ∧ compNat f ∧ (∀ i, 1≤f i) ∧
    (∀ x, ∃ t r, M.exec x (fun _=>false) t (initial M)=some r) ∧
    ∀ (n : Nat) (g : Graph n) (p : Fml RAtom), C n g → p.scoped RAtom.vars [] → p.all (queryOK false) (fun _=>True) →
    ∃ r, M.exec (upperGraphCode g ++ qcode p) (fun _=>false) (f (qcode p).length*(n+1)^d) (initial M)=some r ∧
      (r.yes=true ↔ graphTruth g (fun _ _=>False) p (fun _=>none))

def Dcpo (X : Type) [PartialOrder X] := ∀ S : Set X, S.Nonempty → DirectedOn (·≤·) S → ∃ s, IsLUB S s
def scOpen {X : Type} [PartialOrder X] (U : Set X) := IsUpperSet U ∧
  ∀ S : Set X, S.Nonempty → DirectedOn (·≤·) S → ∀ x ∈ U, IsLUB S x → ∃ y ∈ S, y ∈ U
def valuation {X : Type} [PartialOrder X] (μ : Set X → ENNReal) := μ ∅=0 ∧ μ Set.univ≤1 ∧
  (∀ U V, scOpen U → scOpen V → U⊆V → μ U≤μ V) ∧
  (∀ U V, scOpen U → scOpen V → μ U+μ V=μ (U∪V)+μ (U∩V)) ∧
  ∀ S : Set (Set X), S.Nonempty → DirectedOn (·⊆·) S → (∀ U ∈ S, scOpen U) → μ (⋃₀ S)=sSup (μ '' S)
theorem strictLevelsOpen {X : Type} [PartialOrder X] {f : X → ENNReal}
    (hf : ScottContinuous f) (t : ENNReal) : scOpen {x | t < f x} := by
  constructor
  · intro x y hxy hx
    exact lt_of_lt_of_le hx (hf.monotone hxy)
  · intro S hS hd x hx hsup
    change t < f x at hx
    by_contra hn
    apply (not_le_of_gt hx)
    apply (hf hS hd hsup).2
    rintro _ ⟨y,hy,rfl⟩
    exact le_of_not_gt (fun h => hn ⟨y,hy,h⟩)

/-- Canonical extension from Scott opens. Values a total Lean function happens
to assign to nonopens cannot influence the integral. -/
noncomputable def openValue {X : Type} [PartialOrder X] (μ : Set X → ENNReal) (S : Set X) :=
  sSup {r | ∃ U : Set X, scOpen U ∧ U ⊆ S ∧ r=μ U}
theorem openValue_eq {X : Type} [PartialOrder X] {μ : Set X → ENNReal}
    (hμ : valuation μ) {S : Set X} (hs : scOpen S) : openValue μ S=μ S := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨U, hu, sub, rfl⟩
    exact hμ.2.2.1 U S hu hs sub
  · exact le_sSup ⟨S,hs,fun _ hv => hv,rfl⟩
/-- The layer-cake integral from the statement, using Lebesgue measure on
the positive real threshold axis; the singleton at zero has zero measure. -/
noncomputable def choquet {X : Type} [PartialOrder X] (μ : Set X → ENNReal) (h : X → ENNReal) : ENNReal :=
  MeasureTheory.lintegral (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
    (fun t : ℝ => openValue μ {x | ENNReal.ofReal t < h x})
/-- On its stated domain this is exactly the integral of the valuation's
own open-level values, regardless of the encoding of nonopen subsets. -/
theorem choquet_layerCake {X : Type} [PartialOrder X] {μ : Set X → ENNReal}
    (hμ : valuation μ) {h : X → ENNReal} (hh : ScottContinuous h) :
    choquet μ h=MeasureTheory.lintegral (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))
      (fun t : ℝ => μ {x | ENNReal.ofReal t < h x}) := by
  unfold choquet
  congr 1
  funext t
  exact openValue_eq hμ (strictLevelsOpen hh _)

def TCS7428 := ∀ (X Y : Type) [PartialOrder X] [PartialOrder Y], Dcpo X → Dcpo Y →
  ∀ (μ : Set X → ENNReal) (ν : Set Y → ENNReal), valuation μ → valuation ν → ∀ f : X×Y → ENNReal,
  ScottContinuous f → choquet μ (fun x => choquet ν (fun y => f (x,y)))=choquet ν (fun y => choquet μ (fun x => f (x,y)))

inductive Lam | var (n : Nat) | app (u v : Lam) | abs (u : Lam)
def Lam.lift (k : Nat) : Lam → Lam
  | .var i => .var (if k ≤ i then i+1 else i) | .app u v => .app (u.lift k) (v.lift k) | .abs u => .abs (u.lift (k+1))
def Lam.subst (k : Nat) (v : Lam) : Lam → Lam
  | .var i => if i=k then v else .var (if k < i then i-1 else i)
  | .app p q => .app (Lam.subst k v p) (Lam.subst k v q) | .abs u => .abs (Lam.subst (k+1) (v.lift 0) u)
inductive Beta : Lam → Lam → Prop where
  | contract (u v) : Beta (.app (.abs u) v) (Lam.subst 0 v u)
  | appL {u v} (w) : Beta u v → Beta (.app u w) (.app v w)
  | appR {u v} (w) : Beta u v → Beta (.app w u) (.app w v)
  | abs {u v} : Beta u v → Beta (.abs u) (.abs v)
abbrev SMap (D : Type) [PartialOrder D] := {f : D → D // ScottContinuous f}
def TCS6570 := ∃ (D : Type) (ord : PartialOrder D), @Dcpo D ord ∧ (∃ b : D, ∀ x, b≤x) ∧
  ∃ (F : D → SMap D) (L : SMap D → D) (interp : (Nat → D) → Lam → D), ScottContinuous F ∧ ScottContinuous L ∧
  (∀ f, F (L f)=f) ∧ (∀ v i, interp v (.var i)=v i) ∧ (∀ v u w, interp v (.app u w)=(F (interp v u)).val (interp v w)) ∧
  (∀ v u, ∃ fn : SMap D, (∀ x, fn.val x=interp (fun i => i.casesOn x v) u) ∧ interp v (.abs u)=L fn) ∧
  ∀ u w, (∀ v, interp v u=interp v w) ↔ Relation.EqvGen Beta u w
end AtlasA
end


/- Source: Atlas500/GroupA/Languages.lean -/
section
namespace AtlasA
attribute [local instance] Classical.propDecidable
structure VPA (a q z : Nat) where
  start : Fin q
  final : Fin q → Bool
  role : Fin a → Fin 3
  push : Fin q → Fin a → Option (Fin z) → Option (Fin q × Fin z)
  pop : Fin q → Fin a → Fin z → Option (Fin q)
  internal : Fin q → Fin a → Option (Fin z) → Option (Fin q)
def VPA.step {a q z} (A : VPA a q z) (s : Fin q × List (Fin z)) (c : Fin a) : Option (Fin q × List (Fin z)) :=
  match (A.role c).val with
  | 0 => (A.push s.1 c s.2.head?).map (fun (q,v) => (q,v::s.2))
  | 1 => match s.2 with | [] => none | v::vs => (A.pop s.1 c v).map (·,vs)
  | _ => (A.internal s.1 c s.2.head?).map (·,s.2)
def VPA.accept {a q z} (A : VPA a q z) (w : Word a) := ∃ t, w.foldlM A.step (A.start,[])=some (t,[]) ∧ A.final t=true
inductive AK | and | or | neg | oracle deriving DecidableEq
structure AGate where
  kind : AK
  wires : List Nat
def reducedTo (K L : Lang) := ∃ c d k : Nat, ∀ n, ∃ (gs : List AGate) (out : Nat),
  let mask:=gs.foldl (fun (acc : Bits) g => acc++[g.kind=.oracle || g.wires.any (fun i => acc.getD i false)]) (List.replicate (n+2) false)
  let depth:=gs.foldl (fun (acc : List Nat) g => acc++[1+(g.wires.map (fun i => acc.getD i 0)).foldl max 0]) (List.replicate (n+2) 0)
  gs.length+(gs.map (fun g => g.wires.length)).sum ≤ poly c k n ∧ out<n+2+gs.length ∧ depth.getD out 0 ≤ d ∧
  (∀ i : Fin gs.length, let g:=gs[i]; (∀ j ∈ g.wires, j<n+2+i.val) ∧ (g.kind=.neg → g.wires.length=1) ∧
    (g.kind=.oracle → ∀ j ∈ g.wires, mask.getD j false=false)) ∧
  ∀ x : Bits, x.length=n → let vals:=gs.foldl (fun (vs : Bits) g => let args:=g.wires.map (fun i => vs.getD i false)
    vs++[match g.kind with | .and => args.all id | .or => args.any id | .neg => !args.getD 0 false | .oracle => decide (L args)]) (x++[false,true])
    K x ↔ vals.getD out false=true
def TCS2243 := ∀ (a q z k : Nat) (A : VPA a q z) (code : Fin a → Bits), 0<k → (∀ x, (code x).length=k) →
  Function.Injective code → let L:=fun x => ∃ w, w.flatMap code=x ∧ A.accept w
    thresholdClass false L ∨ NCone L ∧ ∀ K, NCone K → reducedTo K L

structure ClockAtom (k : Nat) where
  lhs : Fin k
  sub : Option (Fin k)
  bound : Int
  op : Fin 5
def ClockAtom.val {k} (a : ClockAtom k) (v : Fin k → ℝ) :=
  let d:=v a.lhs - a.sub.elim 0 v
  match a.op.val with | 0 => d=a.bound | 1 => d<a.bound | 2 => d≤a.bound | 3 => d>a.bound | _ => d≥a.bound
abbrev ClockGuard (k : Nat) := Fml (Option (ClockAtom k))
structure TimedEdge (a n k : Nat) where
  src : Fin n
  dst : Fin n
  sym : Option (Fin a)
  guard : ClockGuard k
  reset : Finset (Fin k)
def TimedEdge.enabled {a n k} (e : TimedEdge a n k) (v : Fin k → ℝ) :=
  e.guard.eval (fun at₀ (_ : Nat → Unit) => at₀.elim True (·.val v)) (fun _=>())
structure Timed (a n k : Nat) where
  start : Fin n → Bool
  final : Fin n → Bool
  edges : List (TimedEdge a n k)
  guards : ∀ e ∈ edges, e.guard.all (fun _=>True) (fun _=>False)
def optFin {k} (v : Option (Fin k)) := v.elim 0 (fun i => i.val+1)
def Timed.code {a n k} (A : Timed a n k) := [a,n,k].flatMap codeNat ++ List.ofFn A.start ++ List.ofFn A.final ++
  tuple (A.edges.map fun e => [e.src.val,e.dst.val,optFin e.sym].flatMap codeNat ++
    e.guard.code (fun x => x.elim [false] (fun t => true::([t.lhs.val,optFin t.sub,t.op.val].flatMap codeNat ++ intCode t.bound))) ++
    List.ofFn fun i => decide (i ∈ e.reset))
inductive TimedRun {a n k} (A : Timed a n k) : Fin n → (Fin k → ℝ) → ℝ → List (Fin a × ℝ) → Prop where
  | start {q} : A.start q=true → TimedRun A q (fun _=>0) 0 []
  | move {q v time w} {e : TimedEdge a n k} {t : ℝ} :
    TimedRun A q v time w → e ∈ A.edges → e.src=q → time≤t →
    e.enabled (fun i => v i+t-time) →
    TimedRun A e.dst (fun i => if i ∈ e.reset then 0 else v i+t-time) t (w++(e.sym.map (·,t)).toList)
def Timed.lang {a n k} (A : Timed a n k) (w : List (Fin a × ℝ)) := ∃ q v t, A.final q=true ∧ TimedRun A q v t w
def Timed.deterministic {a n k} (A : Timed a n k) := (∃! q, A.start q=true) ∧ (∀ e ∈ A.edges, e.sym≠none) ∧
  ∀ e ∈ A.edges, ∀ f ∈ A.edges, ∀ v : Fin k → ℝ, (∀ i, 0≤v i) → e.src=f.src → e.sym=f.sym →
    e.enabled v → f.enabled v → e.dst=f.dst ∧ e.reset=f.reset
def TCS0138 := Recursive fun x => ∃ (a n m k j : Nat) (A : Timed a n k) (B : Timed a m j), x=pair A.code B.code ∧
  ∃ (l r : Nat) (S : Timed a l r), S.deterministic ∧ ∀ w, (A.lang w → S.lang w) ∧ (S.lang w → ¬B.lang w)

inductive PT (S : Type) | var (i : Nat) | sort (s : S) | app (u v : PT S) | lam (a t : PT S) | pi (a t : PT S)
def PT.lift {S} (k : Nat) : PT S → PT S
  | .var i => .var (if k ≤ i then i+1 else i) | .sort s => .sort s
  | .app u v => .app (u.lift k) (v.lift k) | .lam a t => .lam (a.lift k) (t.lift (k+1))
  | .pi a t => .pi (a.lift k) (t.lift (k+1))
def PT.sub {S} (k : Nat) (v : PT S) : PT S → PT S
  | .var i => if i=k then v else .var (if k < i then i-1 else i) | .sort s => .sort s
  | .app a b => .app (PT.sub k v a) (PT.sub k v b)
  | .lam a t => .lam (PT.sub k v a) (PT.sub (k+1) (v.lift 0) t)
  | .pi a t => .pi (PT.sub k v a) (PT.sub (k+1) (v.lift 0) t)
inductive BStep {S} : PT S → PT S → Prop where
  | beta (a t v) : BStep (.app (.lam a t) v) (PT.sub 0 v t)
  | appL {s t} (u) : BStep s t → BStep (.app s u) (.app t u)
  | appR {s t} (u) : BStep s t → BStep (.app u s) (.app u t)
  | lamL {s t} (u) : BStep s t → BStep (.lam s u) (.lam t u)
  | lamR {s t} (u) : BStep s t → BStep (.lam u s) (.lam u t)
  | piL {s t} (u) : BStep s t → BStep (.pi s u) (.pi t u)
  | piR {s t} (u) : BStep s t → BStep (.pi u s) (.pi u t)
inductive Typing {S : Type} (ax : S → S → Prop) (rule : S → S → S → Prop) : List (PT S) → PT S → PT S → Prop where
  | axiom {s t} : ax s t → Typing ax rule [] (.sort s) (.sort t)
  | var {Γ A s} : Typing ax rule Γ A (.sort s) → Typing ax rule (A::Γ) (.var 0) (A.lift 0)
  | weak {Γ t A C s} : Typing ax rule Γ t A → Typing ax rule Γ C (.sort s) → Typing ax rule (C::Γ) (t.lift 0) (A.lift 0)
  | pi {Γ A B s t r} : Typing ax rule Γ A (.sort s) → Typing ax rule (A::Γ) B (.sort t) → rule s t r →
      Typing ax rule Γ (.pi A B) (.sort r)
  | lam {Γ A B t s} : Typing ax rule (A::Γ) t B → Typing ax rule Γ (.pi A B) (.sort s) → Typing ax rule Γ (.lam A t) (.pi A B)
  | app {Γ A B t u} : Typing ax rule Γ t (.pi A B) → Typing ax rule Γ u A → Typing ax rule Γ (.app t u) (PT.sub 0 u B)
  | conv {Γ t A B s} : Typing ax rule Γ t A → Typing ax rule Γ B (.sort s) → Relation.EqvGen BStep A B → Typing ax rule Γ t B
def TCS6583 := ∀ (S : Type) (ax : S→S→Prop) (rules : S→S→S→Prop),
  (∀ Γ t T, Typing ax rules Γ t T → ∃ u, Relation.ReflTransGen BStep t u ∧ ¬∃ w, BStep u w) →
  ∀ Γ t T, Typing ax rules Γ t T → ¬∃ seq : Nat→PT S, seq 0=t ∧ ∀ i, BStep (seq i) (seq (i+1))
end AtlasA
end


/- Source: Atlas500/GroupA/Shared.lean -/
section
namespace AtlasA.Shared
inductive Action where
  | localStep (s : Bits)
  | read (r : Nat) (s : Bits)
  | write (r : Nat) (v s : Bits)
  | tas (r : Nat) (s : Bits)
  | ret (v s : Bits)
def Action.code : Action → Bits
  | .localStep s => codeNat 0++s | .read r s => codeNat 1++codeNat r++s
  | .write r v s => codeNat 2++codeNat r++pair v s | .tas r s => codeNat 3++codeNat r++s
  | .ret v s => codeNat 4++pair v s
structure Program where
  next : Bits → Action
  effective : Computed (fun s => (next s).code)
inductive Request | enqueue (v : Bits) | dequeue | propose (v : Nat)
def Request.code : Request → Bits | .enqueue v => [false,false]++v | .dequeue => [false,true] | .propose v => true::bin v
structure Call (n : Nat) where
  who : Fin n
  arg : Request
  start : Nat
  result : Option (Nat × Bits)
inductive Sched (n : Nat) | invoke (i : Fin n) (q : Request) | tick (i : Fin n)
structure Sys (n : Nat) where
  priv : Fin n → Bits
  pending : Fin n → Option Nat
  reg : Nat → Bits
  bits : Nat → Bool
  history : List (Call n)
  active : Fin n → Bool
def initial {n} (info : Nat) (init : Nat → Bits) : Sys n := ⟨fun i=>natListCode [n,info,i.val+1],fun _=>none,init,fun _=>false,[],fun _=>false⟩
def execute {n} (p : Program) (bound : Option Nat) (once : Bool) (inputs : Fin n → Fin n) (t : Nat) (ev : Sched n) (s : Sys n) : Sys n :=
  match ev with
  | .invoke i req =>
    let accepted := match req with
      | .enqueue _ | .dequeue => !once
      | .propose v => once && !s.active i && (v=(inputs i).val+1)
    if (s.pending i).isSome || !accepted then s else
      {s with priv:=Function.update s.priv i (tuple [[false],s.priv i,req.code]),
              pending:=Function.update s.pending i (some t), active:=Function.update s.active i true,
              history:=s.history++[⟨i,req,t,none⟩]}
  | .tick i => match s.pending i with
    | none => s
    | some birth =>
      let upd := fun x => {s with priv:=Function.update s.priv i x}
      let legal := fun (r : Nat) => bound.elim true (fun k => decide (r<k))
      match p.next (s.priv i) with
      | .localStep v => upd v
      | .read r h => if legal r then upd (tuple [[true],h,s.reg r]) else s
      | .write r v h => if legal r then {upd h with reg:=Function.update s.reg r v} else s
      | .tas r h => if once then s else {upd (tuple [[true],h,[s.bits r]]) with bits:=Function.update s.bits r true}
      | .ret v h => {upd h with pending:=Function.update s.pending i none, history:=s.history.map fun c =>
          if c.start=birth then {c with result:=some (t,v)} else c}
def config {n} (p : Program) (B : Option Nat) (once : Bool) (I : Fin n → Fin n) (s : Sys n)
    (scheduler : Nat → Sched n) : Nat → Sys n
  | 0 => s | t+1 => execute p B once I t (scheduler t) (config p B once I s scheduler t)
def finished {n} (s : Sys n) (t : Nat) := ∃ c ∈ s.history, c.start=t ∧ c.result.isSome=true
def TCS7337 := ∀ (n k r : Nat), 1≤k → k<n → ∀ (p : Program) (init : Nat → Bits),
  (∀ (I : Fin n → Fin n) (sched : Nat → Sched n) (t : Nat),
    let s:=config p (some r) true I (initial k init) sched t
    let decisions:=s.history.filterMap fun c => c.result.map Prod.snd
    (decisions.toFinset.card≤k ∧ ∀ v ∈ decisions, ∃ c ∈ s.history, ∃ j, c.arg=.propose j ∧ v=bin j) ∧
    ∀ i birth, s.pending i=some birth → ∃ f, finished (config p (some r) true I s (fun _=>.tick i) f) birth) →
  n-k+1≤r
def fifo (queue : List Bits) : Request → Option (Bits × List Bits)
  | .enqueue x => some ([false,false],queue++[x])
  | .dequeue => match queue with | [] => some ([false,true],[]) | x::xs => some (true::x,xs)
  | .propose _ => none
def sequential {n} (queue : List Bits) : List (Call n) → Prop
  | [] => True
  | c::cs => ∃ v q, fifo queue c.arg=some (v,q) ∧ (∀ t b, c.result=some (t,b) → b=v) ∧ sequential q cs
def linearizable {n} (hs : List (Call n)) :=
  ∃ linear : List (Call n), (linear.map Call.start).Nodup ∧ (∀ c ∈ linear, c ∈ hs) ∧
    (∀ c ∈ hs, c.result.isSome=true → c ∈ linear) ∧
    linear.Pairwise (fun a b => ¬∃ t v, b.result=some (t,v) ∧ t<a.start) ∧ sequential [] linear
def TCS3416 := ∀ n ≥ 2, ∃ p : Program, ∀ sched : Nat → Sched n,
  let s := config p none false id (initial 0 (fun _=>[])) sched
  (∀ t, linearizable (s t).history) ∧
  ∀ t i birth, (s t).pending i=some birth → (∀ m, ∃ j ≥ m, sched j=.tick i) → ∃ j ≥ t, finished (s j) birth
end AtlasA.Shared
end


/-- The TCS-6563 predicate from this collection of definitions. -/
noncomputable def TCS500_A_Transducers := @AtlasA.TCS6563


