-- Prove2me | Definitions.hex_58.hex_7e.Def_TCS500_A_Concurrency
-- name    : TCS500_A_Concurrency
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:27.132945+00:00
-- url     : https://prove2.me/theorems/587e5d82-23b2-5161-a21b-d687fc3b3e9f
-- title:
--   TCS500 · Partial-order models, proof systems and probabilistic automata
-- statement:
--   Defines partial-order executions, the resolution proof model, and acceptance in probabilistic automata.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-5651, TCS-6359, TCS-7239.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Pomsets.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Resolution.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/ProbAutomata.lean

import Definitions.hex_f6.hex_e0.Def_TCS500_A_Transducers

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupA/Pomsets.lean -/
section
namespace AtlasA.CKA
inductive E (a : Nat) | zero | one | letter (i : Fin a) | add (x y : E a) | prod (par : Bool) (x y : E a)
                      | iter (par : Bool) (x : E a)
def E.code {a} : E a → Bits
  | .zero => codeNat 0 | .one => codeNat 1 | .letter i => codeNat 2++codeNat i.val
  | .add x y => codeNat 3++x.code++y.code | .prod b x y => codeNat 4++[b]++x.code++y.code | .iter b x => codeNat 5++[b]++x.code
def E.sub {a} (f : Fin a → E a) : E a → E a
  | .zero => .zero | .one => .one | .letter i => f i | .add x y => .add (x.sub f) (y.sub f)
  | .prod b x y => .prod b (x.sub f) (y.sub f) | .iter b x => .iter b (x.sub f)
inductive SP (a : Nat) | nil | leaf (v : Fin a) | prod (par : Bool) (l r : SP a)
def SP.events {a} : SP a → List (Bits × Fin a)
  | .nil => [] | .leaf v => [([],v)] | .prod _ l r =>
    (l.events.map (fun (p,v) => (false::p,v)))++r.events.map (fun (p,v) => (true::p,v))
def SP.before {a} : SP a → Bits → Bits → Prop
  | .prod par l r,i::is,j::js => if i=j then if i then r.before is js else l.before is js else par=false ∧ i=false
  | _,_,_ => False
def refines {a} (P Q : SP a) := ∃ e : Fin Q.events.length ≃ Fin P.events.length,
  (∀ i, (Q.events[i]).2=(P.events[e i]).2) ∧ ∀ i j, Q.before Q.events[i].1 Q.events[j].1 →
    P.before P.events[e i].1 P.events[e j].1
def meaning {a} : E a → SP a → Prop
  | .zero,_ => False | .one,p => p=.nil | .letter i,p => p=.leaf i
  | .add x y,p => meaning x p ∨ meaning y p
  | .prod b x y,p => ∃ l r, p=.prod b l r ∧ meaning x l ∧ meaning y r
  | .iter b x,p => ∃ ps : List (SP a), (∀ q ∈ ps, meaning x q) ∧ p=ps.foldr (.prod b) .nil
def leSemantic {a} (x y : E a) := ∀ p, meaning x p → ∃ q, meaning y q ∧ refines p q
inductive Der {a} : E a → E a → Prop
  | refl (x) : Der x x
  | sym {x y} : Der x y → Der y x
  | trans {x y z} : Der x y → Der y z → Der x z
  | subst {x y} (f) : Der x y → Der (E.sub f x) (E.sub f y)
  | plus {x y u v} : Der x y → Der u v → Der (.add x u) (.add y v)
  | mul {x y u v} (b) : Der x y → Der u v → Der (.prod b x u) (.prod b y v)
  | star {x y} (b) : Der x y → Der (.iter b x) (.iter b y)
  | addAssoc (x y z) : Der (.add (.add x y) z) (.add x (.add y z))
  | addComm (x y) : Der (.add x y) (.add y x)
  | idem (x) : Der (.add x x) x
  | addZero (x) : Der (.add x .zero) x
  | assoc (b x y z) : Der (.prod b (.prod b x y) z) (.prod b x (.prod b y z))
  | leftOne (b x) : Der (.prod b .one x) x
  | rightOne (b x) : Der (.prod b x .one) x
  | leftZero (b x) : Der (.prod b .zero x) .zero
  | rightZero (b x) : Der (.prod b x .zero) .zero
  | distL (b x y z) : Der (.prod b (.add x y) z) (.add (.prod b x z) (.prod b y z))
  | distR (b x y z) : Der (.prod b x (.add y z)) (.add (.prod b x y) (.prod b x z))
  | unfoldL (b x) : Der (.add .one (.prod b x (.iter b x))) (.iter b x)
  | unfoldR (b x) : Der (.add .one (.prod b (.iter b x) x)) (.iter b x)
  | indL (b x y) : Der (.add (.prod b x y) y) y → Der (.add (.prod b (.iter b x) y) y) y
  | indR (b x y) : Der (.add (.prod b y x) y) y → Der (.add (.prod b y (.iter b x)) y) y
  | parComm (x y) : Der (.prod true x y) (.prod true y x)
  | interchange (x y z w) : Der (.add (.prod false (.prod true x z) (.prod true y w))
      (.prod true (.prod false x y) (.prod false z w))) (.prod true (.prod false x y) (.prod false z w))
def TCS6359 (decidableAnswer completeAnswer : Bool) :=
  (decidableAnswer=true ↔ Recursive (fun z => ∃ (a : Nat) (x y : E a), z=codeNat a++pair x.code y.code ∧ leSemantic x y)) ∧
  (completeAnswer=true ↔ ∀ (a : Nat) (x y : E a), leSemantic x y → Der (.add x y) y)
end AtlasA.CKA
end


/- Source: Atlas500/GroupA/Resolution.lean -/
section
namespace AtlasA.CDCL
abbrev Lit := Nat × Bool
abbrev Clause := Finset Lit
abbrev DB := Finset Clause
def litC (l : Lit) := codeNat l.1++[l.2]
noncomputable def clauseC (c : Clause) := tuple ((c.toList.map litC).mergeSort)
noncomputable def dbC (D : DB) := tuple ((D.toList.map clauseC).mergeSort)
def resolvent (A B : Clause) (l : Lit) := A.erase l ∪ B.erase (l.1,!l.2)
inductive ResLine | given (c : Clause) | resolve (i j : Nat) (l : Lit) (c : Clause)
def ResLine.clause : ResLine → Clause | .given c | .resolve _ _ _ c => c
noncomputable def ResLine.code : ResLine → Bits | .given c => false::clauseC c | .resolve i j l c => true::(codeNat i++codeNat j++litC l++clauseC c)
def refutes (F : DB) (π : List ResLine) := ∃ final, π.getLast?=some final ∧ final.clause=∅ ∧
  ∀ h : Fin π.length, match π[h] with
    | .given c => c ∈ F
    | .resolve i j l c => i<h.val ∧ j<h.val ∧ ∃ A B, π[i]?=some A ∧ π[j]?=some B ∧
      l ∈ A.clause ∧ (l.1,!l.2) ∈ B.clause ∧ c=resolvent A.clause B.clause l
structure Entry where
  lit : Lit
  reason : Option Clause
abbrev Trail := List Entry
def free (h : Trail) (v : Nat) := ∀ e ∈ h, e.lit.1≠v
def falseLit (h : Trail) (l : Lit) := ∃ e ∈ h, e.lit=(l.1,!l.2)
def conflict (h : Trail) (C : Clause) := ∀ l ∈ C, falseLit h l
def unit (h : Trail) (C : Clause) (l : Lit) := l ∈ C ∧ free h l.1 ∧ ∀ other ∈ C, other≠l → falseLit h other
def level (h : Trail) := h.countP fun e => e.reason.isNone
def levelOf (h : Trail) (l : Lit) := level (h.take ((h.findIdx fun e => e.lit.1=l.1)+1))
def trimmed (h : Trail) (k : Nat) := h.takeWhile fun e => levelOf h e.lit≤k
structure AnalysisLine where
  pivot : Lit
  reason : Clause
  result : Clause
noncomputable def AnalysisLine.code (t : AnalysisLine) := litC t.pivot++pair (clauseC t.reason) (clauseC t.result)
def analysis (h : Trail) (C : Clause) : List AnalysisLine → Clause → Prop
  | [],D => D=C
  | s::ss,D => s.pivot ∈ C ∧ (s.pivot.1,!s.pivot.2) ∈ s.reason ∧
    (∃ e ∈ h, e.lit=(s.pivot.1,!s.pivot.2) ∧ e.reason=some s.reason) ∧
    s.result=resolvent C s.reason s.pivot ∧ conflict h s.result ∧ analysis h s.result ss D
inductive Action | prop (R : Clause) (l : Lit) | decision (drop : DB) (l : Lit)
                 | clash (K : Clause) (steps : List AnalysisLine) (C R : Clause) (l : Lit)
noncomputable def Action.code : Action → Bits
  | .prop R l => codeNat 0++pair (clauseC R) (litC l)
  | .decision D l => codeNat 1++pair (dbC D) (litC l)
  | .clash K ss C R l => codeNat 2++tuple [clauseC K,tuple (ss.map AnalysisLine.code),clauseC C,clauseC R,litC l]
def legal (F D : DB) (h : Trail) : List Action → Prop
  | [] => level h=0 ∧ ∃ c ∈ D, conflict h c
  | .prop R l::ss => (∀ c ∈ D, ¬conflict h c) ∧ R ∈ D ∧ unit h R l ∧ legal F D (h++[⟨l,some R⟩]) ss
  | .decision drop l::ss =>
    (∀ c ∈ D, ¬conflict h c ∧ ¬∃ v, unit h c v) ∧ free h l.1 ∧
    (∃ c ∈ F, ∃ t ∈ c, t.1=l.1) ∧ drop⊆D ∧ Disjoint drop F ∧
    (∀ e ∈ h, ∀ R, e.reason=some R → R ∉ drop) ∧ legal F (D\drop) (h++[⟨l,none⟩]) ss
  | .clash K steps C R l::ss =>
    K ∈ D ∧ conflict h K ∧ level h>0 ∧ (steps.map fun s => s.pivot.1).Nodup ∧ analysis h K steps C ∧
    ∃! top : Lit, top ∈ C ∧ levelOf h top=level h ∧
      (∀ v ∈ C, levelOf h v=level h → v=top) ∧
      let jump := ((C.erase top).toList.map (levelOf h)).foldl max 0
      let h' := trimmed h jump; let D' := insert C D
      R ∈ D' ∧ unit h' R l ∧ legal F D' (h'++[⟨l,some R⟩]) ss
def TCS7239 := ∃ f, FP f ∧ ∀ (F : DB) (π : List ResLine), (∀ c ∈ F, ∀ l ∈ c, 0<l.1) → refutes F π →
  ∃ ss, legal F F [] ss ∧ f (pair (dbC F) (tuple (π.map ResLine.code)))=tuple (ss.map Action.code)
end AtlasA.CDCL
end


/- Source: Atlas500/GroupA/ProbAutomata.lean -/
section
namespace AtlasA
structure OmegaAut (a n : Nat) where
  start : Fin n
  trans : Fin n → Fin a → Fin n → Bool
  total : ∀ i l, ∃ j, trans i l j=true
  pri : Fin n → Fin a → Fin n → Nat
def OmegaAut.code {a n} (A : OmegaAut a n) := [a,n,A.start.val].flatMap codeNat ++
  (List.ofFn fun i => (List.ofFn fun l => (List.ofFn fun j => if A.trans i l j then true::codeNat (A.pri i l j) else [false]).flatten).flatten).flatten
def OmegaAut.accept {a n} (A : OmegaAut a n) (büchi : Bool) (w : Nat → Fin a) (p : Nat → Fin n) :=
  p 0=A.start ∧ (∀ i, A.trans (p i) (w i) (p (i+1))=true) ∧
  let inf := fun d => ∀ t : Nat, ∃ i ≥ t, A.pri (p i) (w i) (p (i+1))=d
  if büchi then inf 1 else ∃ d, d%2=0 ∧ inf d ∧ ∀ e, inf e → e≤d
def OmegaAut.GFG {a n} (A : OmegaAut a n) := ∃ strat : List (Fin a) → Fin n,
  strat []=A.start ∧ (∀ x l, A.trans (strat x) l (strat (x++[l]))=true) ∧
  ∀ w, (∃ p, A.accept false w p) → A.accept false w (fun t => strat ((List.range t).map w))
structure MDP (a s u : Nat) where
  start : Fin s
  enabled : Fin s → Fin u → Bool
  total : ∀ i, ∃ j, enabled i j=true
  emit : Fin s → Fin u → Fin a
  kernel : Fin s → Fin u → Fin s → ENNReal
  prob : ∀ i j, enabled i j=true → ∑ k, kernel i j k=1
/-- Outer probability from countable covers by finite-prefix cylinders. On the
omega-regular events here this agrees with their path measure. -/
noncomputable def cylinderProb {α : Type} (mass : List α → ENNReal) (event : (Nat → α) → Prop) :=
  sInf {v : ENNReal | ∃ cover : Nat → Option (List α),
    (∀ w, event w → ∃ i xs, cover i=some xs ∧ ∀ k : Fin xs.length, xs[k]=w k.val) ∧
    v=∑' i : Nat, (cover i).elim 0 mass}
abbrev Obs (s u : Nat) := Fin u × Fin s
def semanticAt {a s u} (M : MDP a s u) (h : List (Obs s u)) := h.getLast?.elim M.start Prod.snd
def labelPath {a s u} (M : MDP a s u) (w : Nat → Obs s u) (t : Nat) :=
  M.emit (semanticAt M ((List.range t).map w)) (w t).1
def semPolicy {a s u} (M : MDP a s u) (π : List (Obs s u) → Fin u → ENNReal) :=
  ∀ h, (∑ j, π h j)=1 ∧ ∀ j, M.enabled (semanticAt M h) j=false → π h j=0
noncomputable def pathMass {α} (step : List α → α → ENNReal) (x : List α) := ∏ i : Fin x.length, step (x.take i.val) x[i]
noncomputable def semValue {a s u n} (M : MDP a s u) (A : OmegaAut a n) := sSup {v : ENNReal |
  ∃ π : List (Obs s u) → Fin u → ENNReal, semPolicy M π ∧ v=cylinderProb
    (pathMass fun h e => π h e.1 * M.kernel (semanticAt M h) e.1 e.2)
    (fun w => ∃ p, A.accept true (labelPath M w) p)}
abbrev ProductObs (s u n : Nat) := (Fin u × Fin n) × Fin s
noncomputable def synValue {a s u n} (M : MDP a s u) (A : OmegaAut a n) :=
  let project := fun (e : ProductObs s u n) => (e.1.1,e.2)
  let curr := fun (h : List (ProductObs s u n)) => semanticAt M (h.map project)
  let aut := fun (h : List (ProductObs s u n)) => h.getLast?.elim A.start (fun e=>e.1.2)
  sSup {v : ENNReal | ∃ π : List (ProductObs s u n) → Fin u × Fin n → ENNReal,
    (∀ h, (∑ j, π h j)=1 ∧ ∀ j, (M.enabled (curr h) j.1=false ∨ A.trans (aut h) (M.emit (curr h) j.1) j.2=false) → π h j=0) ∧
    v=cylinderProb (pathMass fun h e => π h e.1 * M.kernel (curr h) e.1.1 e.2)
      (fun w => A.accept true (labelPath M (fun t => project (w t))) (fun t => aut ((List.range t).map w)))}
def completeFor (C : Lang → Prop) (L : Lang) := C L ∧ ∀ X, C X → Reduction X L
def parityRecognition : Lang := fun x => ∃ (a n : Nat) (A : OmegaAut a n), 0<a ∧ x=A.code ∧ A.GFG
def buchiRecognition : Lang := fun x => ∃ (a n : Nat) (A : OmegaAut a n), 0<a ∧ x=A.code ∧
  (∀ i l j, A.trans i l j=true → A.pri i l j≤1) ∧ ∀ (s u : Nat) (M : MDP a s u), semValue M A=synValue M A
/-- The two class predicates are the independently specified inputs of an
answer. Each needs both an upper bound and reductions for all its members. -/
def TCS5651 (parityClass büchiClass : Lang → Prop) :=
  completeFor parityClass parityRecognition ∧ completeFor büchiClass buchiRecognition
end AtlasA
end


/-- The TCS-7239 predicate from this collection of definitions. -/
noncomputable def TCS500_A_Concurrency := @AtlasA.CDCL.TCS7239


