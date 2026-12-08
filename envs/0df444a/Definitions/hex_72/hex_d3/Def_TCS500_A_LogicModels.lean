-- Prove2me | Definitions.hex_72.hex_d3.Def_TCS500_A_LogicModels
-- name    : TCS500_A_LogicModels
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:05.378284+00:00
-- url     : https://prove2.me/theorems/72d38994-1341-55c6-8b39-8075da2155ee
-- title:
--   TCS500 · Categories with families and an impredicative universe
-- statement:
--   Defines categories with families, their term and type operations, and the specification of an impredicative universe.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-6112.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Families.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/ImpredicativeUniverse.lean

import Std

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupA/Families.lean -/
section
namespace AtlasA.Families
/-! A single carrier packages contexts, substitutions, types and terms. The
four predicates select their fibers. Operations outside their typed domains are
irrelevant; any set-based category with families can use their disjoint union
with a dummy element as its carrier. -/
structure CWF (X : Type) where
  ctx : X → Prop
  arr : X → X → X → Prop
  ty : X → X → Prop
  tm : X → X → X → Prop
  one : X
  bang : X → X
  id : X → X
  comp : X → X → X
  subTy : X → X → X
  subTm : X → X → X
  ext : X → X → X
  proj : X → X → X
  last : X → X → X
  pair : X → X → X → X → X
  op : Nat → X → List X → X

def cwf {X} (M : CWF X) :=
  M.ctx M.one ∧
  (∀ Γ, M.ctx Γ → M.arr Γ M.one (M.bang Γ) ∧ M.arr Γ Γ (M.id Γ) ∧
    ∀ t, M.arr Γ M.one t → t=M.bang Γ) ∧
  (∀ Γ Δ σ, M.arr Δ Γ σ → M.ctx Γ ∧ M.ctx Δ ∧ M.comp (M.id Γ) σ=σ ∧ M.comp σ (M.id Δ)=σ) ∧
  (∀ Γ Δ Θ σ τ, M.arr Δ Γ σ → M.arr Θ Δ τ → M.arr Θ Γ (M.comp σ τ) ∧
    ∀ Z ρ, M.arr Z Θ ρ → M.comp (M.comp σ τ) ρ=M.comp σ (M.comp τ ρ)) ∧
  (∀ Γ A, M.ty Γ A → M.ctx Γ ∧ M.subTy A (M.id Γ)=A ∧ M.ctx (M.ext Γ A) ∧
    M.arr (M.ext Γ A) Γ (M.proj Γ A) ∧ M.tm (M.ext Γ A) (M.subTy A (M.proj Γ A)) (M.last Γ A) ∧
    ∀ Δ σ, M.arr Δ Γ σ → M.ty Δ (M.subTy A σ) ∧
      ∀ Θ τ, M.arr Θ Δ τ → M.subTy (M.subTy A σ) τ=M.subTy A (M.comp σ τ)) ∧
  (∀ Γ A a, M.tm Γ A a → M.ty Γ A ∧ M.subTm a (M.id Γ)=a ∧
    ∀ Δ σ, M.arr Δ Γ σ → M.tm Δ (M.subTy A σ) (M.subTm a σ) ∧
      ∀ Θ τ, M.arr Θ Δ τ → M.subTm (M.subTm a σ) τ=M.subTm a (M.comp σ τ)) ∧
  (∀ Γ A Δ σ a, M.ty Γ A → M.arr Δ Γ σ → M.tm Δ (M.subTy A σ) a →
    M.arr Δ (M.ext Γ A) (M.pair Γ A σ a) ∧ M.comp (M.proj Γ A) (M.pair Γ A σ a)=σ ∧
    M.subTm (M.last Γ A) (M.pair Γ A σ a)=a) ∧
  ∀ Γ A Δ δ, M.ty Γ A → M.arr Δ (M.ext Γ A) δ →
    M.pair Γ A (M.comp (M.proj Γ A) δ) (M.subTm (M.last Γ A) δ)=δ

/-! An operation's parameters may be types or terms in finite extensions of
its current context. The finite expressions below describe its arity, result
and judgmental equations. They are interpreted in the CWF itself. -/
mutual
  inductive Expr where
    | var (i : Nat) | par (i : Nat) (args : Args) | op (i : Nat) (args : Args) | scope (A body : Expr)
  inductive Args where | nil | cons (x : Expr) (ys : Args)
end
structure Param (X : Type) where
  domains : List X
  isType : Bool
  value : X
def extend {X} (M : CWF X) (Γ σ : X) : List X → List X → X
  | A::As,x::xs => extend M (M.ext Γ A) (M.pair Γ A σ x) As xs
  | _,_ => σ
mutual
  def Expr.eval {X} (M : CWF X) (Γ Δ σ : X) (env : List X) (params : List (Param X)) : Expr → X
    | .var i => env.getD i M.one
    | .par i args =>
      match params[i]? with
      | none => M.one
      | some v => let m := extend M Γ σ v.domains (args.eval M Γ Δ σ env params)
                  if v.isType then M.subTy v.value m else M.subTm v.value m
    | .op i args => M.op i Δ (args.eval M Γ Δ σ env params)
    | .scope A body =>
      let B := A.eval M Γ Δ σ env params
      let π := M.proj Δ B
      body.eval M Γ (M.ext Δ B) (M.comp σ π) (M.last Δ B::env.map (M.subTm · π)) params
  def Args.eval {X} (M : CWF X) (Γ Δ σ : X) (env : List X) (params : List (Param X)) : Args → List X
    | .nil => []
    | .cons x xs => x.eval M Γ Δ σ env params :: xs.eval M Γ Δ σ env params
end
abbrev Term := Nat → Expr
def bvar (level : Nat) : Term := fun d => .var (d-level-1)
def exprs (xs : List Term) (d : Nat) := xs.foldr (fun t l => .cons (t d) l) Args.nil
def param (i : Nat) (xs : List Term := []) : Term := fun d => .par i (exprs xs d)
def op (i : Nat) (xs : List Term) : Term := fun d => .op i (exprs xs d)
def bind (A : Term) (B : Term → Term) : Term := fun d => .scope (A d) (B (bvar d) (d+1))
inductive Spec where
  | type | term (T : Term) | over (A : Term) (next : Term → Spec)
def Spec.compile : Spec → Nat → List Expr × Option Expr
  | .type,_ => ([],none) | .term t,d => ([],some (t d))
  | .over A next,d =>
    let (es,ty) := (next (bvar d)).compile (d+1)
    (A d::es,ty)
def extendDomains {X} (M : CWF X) (Γ : X) (params : List (Param X)) :
    List Expr → X → X → List X → List X × X × X × List X
  | [],Δ,σ,v => ([],Δ,σ,v)
  | a::as,Δ,σ,v =>
    let ty := a.eval M Γ Δ σ v params
    let π := M.proj Δ ty
    let (rest,Θ,τ,w) := extendDomains M Γ params as (M.ext Δ ty) (M.comp σ π) (M.last Δ ty::v.map (M.subTm · π))
    (ty::rest,Θ,τ,w)
def telescopeGood {X} (M : CWF X) : X → List X → Prop
  | _,[] => True | Γ,A::As => M.ty Γ A ∧ telescopeGood M (M.ext Γ A) As
def parameters {X} (M : CWF X) (Γ : X) :
    List Spec → List X → List (Param X) → Option (List (Param X)) → Prop
  | [],[],ps,r => r=some ps
  | spec::ss,x::xs,ps,r =>
    let (binders,target) := spec.compile 0
    let (fields,Δ,σ,env) := extendDomains M Γ ps binders Γ (M.id Γ) []
    telescopeGood M Γ fields ∧ (match target with
    | none => M.ty Δ x | some t => M.tm Δ (t.eval M Γ Δ σ env ps) x) ∧
      parameters M Γ ss xs (ps++[⟨fields,target.isNone,x⟩]) r
  | _,_,_,_ => False
def liftSub {X} (M : CWF X) : List X → X → X → X → X
  | [],_,_,σ => σ
  | A::As,Γ,Δ,σ =>
    let B := M.subTy A σ
    liftSub M As (M.ext Γ A) (M.ext Δ B) (M.pair Γ A (M.comp σ (M.proj Δ B)) (M.last Δ B))
def getAlong {X} (M : CWF X) (Γ Δ σ : X) (v : Param X) :=
  let m := liftSub M v.domains Γ Δ σ
  if v.isType then M.subTy v.value m else M.subTm v.value m
def operation {X} (M : CWF X) (tag : Nat) (inputs : List Spec) (res : Option Term) :=
  ∀ Γ, M.ctx Γ → ∀ xs ps, parameters M Γ inputs xs [] (some ps) →
    let v := M.op tag Γ xs
    (match res with | none => M.ty Γ v | some t => M.tm Γ ((t 0).eval M Γ Γ (M.id Γ) [] ps) v) ∧
    ∀ Δ σ, M.arr Δ Γ σ → M.op tag Δ (ps.map (getAlong M Γ Δ σ)) =
      if res.isNone then M.subTy v σ else M.subTm v σ
def equation {X} (M : CWF X) (inputs : List Spec) (lhs rhs : Term) :=
  ∀ Γ, M.ctx Γ → ∀ xs ps, parameters M Γ inputs xs [] (some ps) →
    (lhs 0).eval M Γ Γ (M.id Γ) [] ps=(rhs 0).eval M Γ Γ (M.id Γ) [] ps
end AtlasA.Families
end


/- Source: Atlas500/GroupA/ImpredicativeUniverse.lean -/
section
namespace AtlasA.Families
namespace DataUniverse
abbrev T := Term
def piT (A : T) (B : T → T) := op 0 [A,bind A B]
def lam (A : T) (B f : T → T) := op 1 [A,bind A B,bind A f]
def ap (A : T) (B : T → T) (f x : T) := op 2 [A,bind A B,f,x]
def sigT (A : T) (B : T → T) := op 3 [A,bind A B]
def mk (A : T) (B : T → T) (a b : T) := op 4 [A,bind A B,a,b]
def pr₁ (A : T) (B : T → T) (p : T) := op 5 [A,bind A B,p]
def pr₂ (A : T) (B : T → T) (p : T) := op 6 [A,bind A B,p]
def split (A : T) (B C : T → T) (d : T → T → T) (p : T) :=
  op 7 [A,bind A B,bind (sigT A B) C,bind A (fun a => bind (B a) (d a)),p]
def path (A a b : T) := op 8 [A,a,b]
def refl (A a : T) := op 9 [A,a]
def jElim (A a : T) (C : T → T → T) (d b p : T) :=
  op 10 [A,a,bind A (fun x => bind (path A a x) (C x)),d,b,p]
def emptyT := op 11 []
def unitT := op 13 []
def star := op 14 []
def unElim (P : T → T) (d z : T) := op 15 [bind unitT P,d,z]
def plus (A B : T) := op 16 [A,B]
def in₁ (A B a : T) := op 17 [A,B,a]
def in₂ (A B b : T) := op 18 [A,B,b]
def cases (A B : T) (C l r : T → T) (z : T) := op 19 [A,B,bind (plus A B) C,bind A l,bind B r,z]
def natT := op 20 []
def zeroT := op 21 []
def suc (n : T) := op 22 [n]
def nElim (C : T → T) (d : T) (f : T → T → T) (n : T) :=
  op 23 [bind natT C,d,bind natT (fun i => bind (C i) (f i)),n]
def U := op 24 []
def el (a : T) := op 25 [a]

def arrows (A B : T) := piT A (fun _ => B)
def applyTo (A B f a : T) := ap A (fun _ => B) f a
def fiber (A B f y : T) := sigT A (fun x => path B (applyTo A B f x) y)
def contr (A : T) := sigT A (fun c => piT A (fun x => path A c x))
def isEquiv (A B f : T) := piT B (fun y => contr (fiber A B f y))
def equiv (A B : T) := sigT (arrows A B) (fun f => isEquiv A B f)
def underlying (A B e : T) := pr₁ (arrows A B) (fun f => isEquiv A B f) e
def isPropT (A : T) := piT A (fun x => piT A (fun y => path A x y))
def pointwise (A : T) (B : T → T) (f g : T) := piT A (fun x => path (B x) (ap A B f x) (ap A B g x))
/-- Path induction with reflexivity mapped to pointwise reflexivity. -/
def happly (A : T) (B : T → T) (f g p : T) :=
  jElim (piT A B) f (fun g' _ => pointwise A B f g')
    (lam A (fun x => path (B x) (ap A B f x) (ap A B f x)) (fun x => refl (B x) (ap A B f x))) g p

def identityMap (A : T) := lam A (fun _ => A) id
def identityFiber (A y : T) := fiber A A (identityMap A) y
def fiberPoint (A y x p : T) := mk A (fun z => path A z y) x p
def fiberCenter (A y : T) := fiberPoint A y y (refl A y)
/-- The fiber of the identity over y contracts to (y,refl). Split a fiber
element (x,p), then induct on p : x=y, where the contraction is reflexivity. -/
def identityIsEquiv (A : T) :=
  lam A (fun y => contr (identityFiber A y)) fun y =>
    let F := identityFiber A y
    let c := fiberCenter A y
    let paths := fun z => piT F (fun u => path F z u)
    mk F paths c (lam F (fun u => path F c u) fun u =>
      split A (fun x => path A x y) (fun v => path F c v)
        (fun x p => jElim A x
          (fun b q => path (identityFiber A b) (fiberCenter A b) (fiberPoint A b x q))
          (refl (identityFiber A x) (fiberCenter A x)) y p) u)
def identityEquiv (A : T) := mk (arrows A A) (fun f => isEquiv A A f) (identityMap A) (identityIsEquiv A)
/-- The canonical code-path to equivalence map is J applied to the identity
equivalence, with no independent operation for a model to choose. -/
def idToEqv (a b p : T) := jElim U a (fun v _ => equiv (el a) (el v)) (identityEquiv (el a)) b p

abbrev Arity := Nat × List Spec × Option T
abbrev Eqn := List Spec × T × T
def t := Spec.type
def e := Spec.term
def p₁ (i : Nat) (x : T) := param i [x]
def p₂ (i : Nat) (x y : T) := param i [x,y]
def P (i : Nat) := param i []
def over := Spec.over

/-- Each entry lists the metavariables in binding order, followed by the result
type (none means a type former). Scoped inputs are interpreted over genuine
context extensions. Functoriality for every entry is imposed by operation. -/
def arities : List Arity :=
  let A := P 0; let B := p₁ 1; let C := p₁ 2
  let ab := [t,over A (fun _ => t)]
  let f := P 2; let g := P 3
  let Jmot := p₂ 2
  let Q := p₁ 0
  let A' := P 0; let B' := P 1
  let paths := path (piT A B) f g; let H := pointwise A B f g
  let codes := path U A' B'; let eqs := equiv (el A') (el B')
  [(0,ab,none), (1,ab++[over A (fun x => e (B x))],some (piT A B)),
   (2,ab++[e (piT A B),e A],some (B (P 3))), (3,ab,none),
   (4,ab++[e A,e (B (P 2))],some (sigT A B)),
   (5,ab++[e (sigT A B)],some A), (6,ab++[e (sigT A B)],some (B (pr₁ A B (P 2)))),
   (7,ab++[over (sigT A B) (fun _ => t),
      over A (fun x => over (B x) (fun y => e (C (mk A B x y)))), e (sigT A B)],some (C (P 4))),
   (8,[t,e A,e A],none), (9,[t,e A],some (path A (P 1) (P 1))),
   (10,[t,e A,over A (fun b => over (path A (P 1) b) (fun _ => t)),
      e (Jmot (P 1) (refl A (P 1))),e A,e (path A (P 1) (P 4))],some (Jmot (P 4) (P 5))),
   (11,[],none), (12,[over emptyT (fun _ => t),e emptyT],some (Q (P 1))),
   (13,[],none), (14,[],some unitT), (15,[over unitT (fun _ => t),e (Q star),e unitT],some (Q (P 2))),
   (16,[t,t],none), (17,[t,t,e A'],some (plus A' B')), (18,[t,t,e B'],some (plus A' B')),
   (19,[t,t,over (plus A' B') (fun _ => t),
     over A' (fun x => e (C (in₁ A' B' x))),over B' (fun y => e (C (in₂ A' B' y))),
     e (plus A' B')],some (C (P 5))),
   (20,[],none),(21,[],some natT),(22,[e natT],some natT),
   (23,[over natT (fun _ => t),e (Q zeroT),over natT (fun n => over (Q n) (fun _ => e (Q (suc n)))),
     e natT],some (Q (P 3))),
   (24,[],none),(25,[e U],none),
   (51,ab++[e (piT A B),e (piT A B)],some (isEquiv paths H (lam paths (fun _ => H) (happly A B f g)))),
   (53,[e U,e U],some (isEquiv codes eqs (lam codes (fun _ => eqs) (idToEqv A' B')))),
   (54,[t,e (isPropT A)],some U),
   (55,[t,e (isPropT A)],some (equiv A (el (op 54 [A,P 1])))),
   (56,[t,e (isPropT A)],some (isPropT (el (op 54 [A,P 1]))))]

def equations : List Eqn :=
  let A := P 0; let B := p₁ 1; let C := p₁ 2; let d := p₂ 3
  let ab := [t,over A (fun _ => t)]
  let Q := p₁ 0
  let A' := P 0; let B' := P 1
  let abcd := ab++[over (sigT A B) (fun _ => t),over A (fun x => over (B x) (fun y => e (C (mk A B x y))))]
  let sumArgs := [t,t,over (plus A' B') (fun _ => t),over A' (fun x => e (C (in₁ A' B' x))),over B' (fun x => e (C (in₂ A' B' x)))]
  let natArgs := [over natT (fun _ => t),e (Q zeroT),over natT (fun n => over (Q n) (fun _ => e (Q (suc n))))]
  [(ab++[over A (fun x => e (B x)),e A],ap A B (lam A B (p₁ 2)) (P 3),p₁ 2 (P 3)),
   (ab++[e (piT A B)],lam A B (fun x => ap A B (P 2) x),P 2),
   (ab++[e A,e (B (P 2))],pr₁ A B (mk A B (P 2) (P 3)),P 2),
   (ab++[e A,e (B (P 2))],pr₂ A B (mk A B (P 2) (P 3)),P 3),
   (abcd++[e A,e (B (P 4))],split A B C d (mk A B (P 4) (P 5)),d (P 4) (P 5)),
   ([t,e A,over A (fun b => over (path A (P 1) b) (fun _ => t)),e (p₂ 2 (P 1) (refl A (P 1)))],
     jElim A (P 1) (p₂ 2) (P 3) (P 1) (refl A (P 1)),P 3),
   ([over unitT (fun _ => t),e (Q star)],unElim Q (P 1) star,P 1),
   (sumArgs++[e A'],cases A' B' C (p₁ 3) (p₁ 4) (in₁ A' B' (P 5)),p₁ 3 (P 5)),
   (sumArgs++[e B'],cases A' B' C (p₁ 3) (p₁ 4) (in₂ A' B' (P 5)),p₁ 4 (P 5)),
   (natArgs,nElim Q (P 1) (p₂ 2) zeroT,P 1),
   (natArgs++[e natT],nElim Q (P 1) (p₂ 2) (suc (P 3)),p₂ 2 (P 3) (nElim Q (P 1) (p₂ 2) (P 3)))]

/-- For each code former, keep both directions of the specified decoding
isomorphism and make both inverse equations strict. Only the product domain
ranges over arbitrary ambient types. The dependent sum domain must be small. -/
structure Closure where
  tag : Nat
  inputs : List Spec
  actual : List T
  decoded : T
def closures : List Closure :=
  let A := P 0; let B := P 1; let F := p₁ 1
  [⟨26,[],[],emptyT⟩,⟨27,[],[],unitT⟩,⟨28,[],[],natT⟩,
   ⟨29,[e U,e U],[A,B],plus (el A) (el B)⟩,
   ⟨30,[e U,over (el A) (fun _ => e U)],[A,bind (el A) F],sigT (el A) (fun x => el (F x))⟩,
   ⟨31,[e U,e (el A),e (el A)],[A,B,P 2],path (el A) B (P 2)⟩,
   ⟨32,[t,over A (fun _ => e U)],[A,bind A F],piT A (fun x => el (F x))⟩]
def closedUnder {X} (M : CWF X) (c : Closure) :=
  let small := el (op c.tag c.actual)
  let f (x : T) := op (c.tag+100) (c.actual++[x])
  let g (x : T) := op (c.tag+200) (c.actual++[x])
  let x := P c.inputs.length
  operation M c.tag c.inputs (some U) ∧
  operation M (c.tag+100) (c.inputs++[e c.decoded]) (some small) ∧
  operation M (c.tag+200) (c.inputs++[e small]) (some c.decoded) ∧
  equation M (c.inputs++[e c.decoded]) (g (f x)) x ∧
  equation M (c.inputs++[e small]) (f (g x)) x

def TCS6112 : Prop := ∃ (X : Type) (M : CWF X), cwf M ∧
  (∀ v ∈ arities, operation M v.1 v.2.1 v.2.2) ∧
  (∀ v ∈ equations, equation M v.1 v.2.1 v.2.2) ∧
  (∀ v ∈ closures, closedUnder M v) ∧
  ¬ ∃ z, M.tm M.one (M.op 11 M.one []) z
end DataUniverse
end AtlasA.Families
end


/-- The TCS-6112 predicate from this collection of definitions. -/
noncomputable def TCS500_A_LogicModels := @AtlasA.Families.DataUniverse.TCS6112


