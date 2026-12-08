-- Prove2me | Definitions.hex_6e.hex_fc.Def_TCS500_B_Riemannian
-- name    : TCS500_B_Riemannian
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:41:12.055908+00:00
-- url     : https://prove2.me/theorems/6efc0810-e451-53d4-b10d-6a586725383f
-- title:
--   TCS500 · Riemannian optimization
-- statement:
--   Defines the geometric and oracle data of Riemannian optimization, admissible objectives, and the resulting optimization criterion.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0722.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/RiemannianExtra.lean

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Connected.Basic

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/RiemannianExtra.lean -/
section
/-! The coordinate tangent vector at x is represented in the distinguished
chart at x. Transition derivatives change its coordinates. The geometry is
specified to the verifier by a smooth atlas and metric; no chart, coefficient,
coordinate or derivative is accessible to the algorithm. -/
namespace TCS500.Full.B.Riemannian
open Classical Set
open scoped BigOperators ContDiff
noncomputable section
abbrev E (d : Nat) := Fin d → ℝ
structure Chart (M : Type) [TopologicalSpace M] (d : Nat) where
  src : Set M
  tgt : Set (E d)
  toCoord : M → E d
  fromCoord : E d → M
  srcOpen : IsOpen src
  tgtOpen : IsOpen tgt
  toMem : MapsTo toCoord src tgt
  fromMem : MapsTo fromCoord tgt src
  left : LeftInvOn fromCoord toCoord src
  right : LeftInvOn toCoord fromCoord tgt
  cont : ContinuousOn toCoord src
  invCont : ContinuousOn fromCoord tgt

structure Atlas (M : Type) [MetricSpace M] (d : Nat) where
  chart : M → Chart M d
  metric : M → E d → Fin d → Fin d → ℝ
  gamma : M → E d → Fin d → Fin d → Fin d → ℝ
variable {M : Type} [MetricSpace M] {d : Nat}
def basisDir (i : Fin d) : E d := fun j=>if i=j then 1 else 0
def change (G : Atlas M d) (a b : M) := (G.chart b).toCoord ∘ (G.chart a).fromCoord
def push (G : Atlas M d) (a b x : M) (v : E d) :=
  (fderiv ℝ (change G a b) ((G.chart a).toCoord x)) v
def innerAt (G : Atlas M d) (a : M) (z v w : E d) : ℝ :=
  ∑ i, ∑ j, G.metric a z i j*v i*w j
def inner (G : Atlas M d) (x : M) := innerAt G x ((G.chart x).toCoord x)
def partialD (f : E d → ℝ) (z : E d) (i : Fin d) := fderiv ℝ f z (basisDir i)
def tensorRules (G : Atlas M d) :=
  (∀ x, x∈(G.chart x).src) ∧
  (∀ a b, ContDiffOn ℝ ∞ (change G a b) ((G.chart a).tgt ∩ (G.chart a).fromCoord ⁻¹' (G.chart b).src)) ∧
  (∀ a i j, ContDiffOn ℝ ∞ (fun z=>G.metric a z i j) (G.chart a).tgt) ∧
  (∀ a z, z∈(G.chart a).tgt → (∀ i j, G.metric a z i j=G.metric a z j i) ∧
    ∀ v:E d, v≠0 → 0 < innerAt G a z v v) ∧
  (∀ a b x, x∈(G.chart a).src → x∈(G.chart b).src → ∀ v w,
    innerAt G a ((G.chart a).toCoord x) v w =
    innerAt G b ((G.chart b).toCoord x) (push G a b x v) (push G a b x w)) ∧
  (∀ a i j k, ContDiffOn ℝ ∞ (fun z=>G.gamma a z k i j) (G.chart a).tgt) ∧
  ∀ a z, z∈(G.chart a).tgt → ∀ i j k,
    2*(∑ h, G.metric a z k h*G.gamma a z h i j) =
      partialD (fun s=>G.metric a s j k) z i + partialD (fun s=>G.metric a s i k) z j -
      partialD (fun s=>G.metric a s i j) z k

def unitI := Icc (0:ℝ) 1
def legLength (G : Atlas M d) (a : M) (c : ℝ → E d) : ℝ :=
  ∫ t in (0:ℝ)..1, Real.sqrt (innerAt G a (c t) (deriv c t) (deriv c t))
inductive Length (G : Atlas M d) : M → M → ℝ → Prop where
  | nil (x) : Length G x x 0
  | leg (a x y z) (c : ℝ → E d) (s : ℝ) : ContDiffOn ℝ 1 c unitI →
    MapsTo c unitI (G.chart a).tgt → (G.chart a).fromCoord (c 0)=x → (G.chart a).fromCoord (c 1)=y →
    Length G y z s → Length G x z (legLength G a c+s)
def lengthMetric (G : Atlas M d) := ∀ x y, dist x y=sInf {s | Length G x y s}
def curvature (G : Atlas M d) (a : M) (z : E d) (l k i j : Fin d) :=
  partialD (fun s=>G.gamma a s l j k) z i - partialD (fun s=>G.gamma a s l i k) z j +
  ∑ h, (G.gamma a z h j k * G.gamma a z l i h - G.gamma a z h i k * G.gamma a z l j h)
def boundedCurvature (G : Atlas M d) (K : ℝ) :=
  ∀ a z, z∈(G.chart a).tgt → ∀ u v : E d,
    let R := fun l=>∑ i, ∑ j, ∑ k, u i*v j*v k*curvature G a z l k i j
    |innerAt G a z R u| ≤ K*(innerAt G a z u u*innerAt G a z v v-(innerAt G a z u v)^2)
def coordinates (G : Atlas M d) (c : ℝ→M) (a : M) := (G.chart a).toCoord ∘ c
def velocity (G : Atlas M d) (c : ℝ→M) (a : M) (t : ℝ) := deriv (coordinates G c a) t
def geodesic (G : Atlas M d) (c : ℝ→M) := Continuous c ∧ ∀ a t, c t∈(G.chart a).src →
  let z:=coordinates G c a; let u:=velocity G c a t
  ContDiffAt ℝ 2 z t ∧ ∀ i, deriv (fun s=>velocity G c a s i) t +
    (∑ j, ∑ k, G.gamma a (z t) i j k*u j*u k)=0
def fromVector (G : Atlas M d) (x : M) (v : E d) (c : ℝ→M) :=
  geodesic G c ∧ c 0=x ∧ velocity G c x 0=v
def minimizing (G : Atlas M d) (x y : M) (c : ℝ→M) := geodesic G c ∧ c 0=x ∧ c 1=y ∧
  ∀ s∈unitI, ∀ t∈unitI, dist (c s) (c t)= |s-t| * dist x y
def stronglyConvex (G : Atlas M d) (D : Set M) := ∀ x∈D, ∀ y∈D, ∃ c, minimizing G x y c ∧
  MapsTo c unitI D ∧ ∀ c', minimizing G x y c' → ∀ t∈unitI, c t=c' t
def parallel (G : Atlas M d) (c : ℝ→M) (V : ℝ→E d) := ∀ a t, c t∈(G.chart a).src →
  let z:=coordinates G c a; let u:=velocity G c a t
  let v:=fun s=>push G (c s) a (c s) (V s)
  DifferentiableAt ℝ v t ∧ ∀ i, deriv (fun s=>v s i) t +
    (∑ j, ∑ k, G.gamma a (z t) i j k * u j * v t k)=0

/-- Each field is tied to the coordinate ODE, including the path along which
transport is performed. These functions are accessible only through instructions. -/
structure Primitives (M : Type) (d : Nat) where
  exp : M → E d → M
  log : M → M → E d
  move : M → E d → E d → E d
def faithful (G : Atlas M d) (D : Set M) (O : Primitives M d) :=
  (∀ x v, ∃ c, fromVector G x v c ∧ c 1=O.exp x v) ∧
  (∀ x∈D, ∀ y∈D, ∃ c, minimizing G x y c ∧ velocity G c x 0=O.log x y) ∧
  ∀ x v w, ∃ c V, fromVector G x v c ∧ c 1=O.exp x v ∧ parallel G c V ∧ V 0=w ∧ V 1=O.move x v w

inductive Value (M : Type) (d : Nat) where
  | empty | scalar (v : ℝ) | index (v : Int) | point (p : M) | tangent (p : M) (v : E d)
inductive Instr where
  | rat (dst : Nat) (q : ℚ) | int (dst : Nat) (z : Int) | copy (dst src : Nat)
  | load (dst address : Nat) | store (address src : Nat)
  | realBin (op : Fin 4) (dst a b : Nat) | realUnary (op : Fin 3) (dst a : Nat)
  | indexBin (op : Fin 5) (dst a b : Nat) | realLt (a b label : Nat) | indexLt (a b label : Nat)
  | jump (label : Nat) | distance (dst x y : Nat) | inner (dst u v : Nat)
  | linear (dst a u b v : Nat)
  | linearRegisters (dst x : Nat) (terms : List (Nat × Nat))
  | linearList (dst x weights vectors count : Nat)
  | exp (dst u : Nat) | log (dst x y : Nat) | transport (dst u v : Nat)
  | objective (x f g : Nat) | returnPoint (x : Nat)
structure State (M : Type) (d : Nat) where
  pc : Nat
  reg : Nat → Value M d
  mem : Int → Value M d
inductive Effect (M : Type) (d : Nat) where
  | next (cost : Nat) (s : State M d)
  | request (p : M) (resume : ℝ → E d → State M d)
  | done (p : M)
def instruction (G : Atlas M d) (D : Set M) (O : Primitives M d) (P : List Instr) (s : State M d) :
    Option (Effect M d) := do
  let rr := fun i => match s.reg i with | .scalar a=>some a | _=>none
  let ii := fun i => match s.reg i with | .index a=>some a | _=>none
  let pt := fun i => match s.reg i with | .point x=>some x | _=>none
  let vv := fun i => match s.reg i with | .tangent x v=>some (x,v) | _=>none
  let next := {s with pc:=s.pc+1}
  let put := fun (cost dst : Nat) v => some (Effect.next cost {next with reg:=Function.update s.reg dst v})
  let jump := fun (yes : Bool) l => some (Effect.next 1 {s with pc:=if yes then l else s.pc+1})
  let geometry:=(d+1)^3
  match ←P[s.pc]? with
  | .rat i q => put 1 i (.scalar q)
  | .int i k => put 1 i (.index k)
  | .copy i j => put 1 i (s.reg j)
  | .load i j => put 1 i (s.mem (←ii j))
  | .store i j => some (.next 1 {next with mem:=Function.update s.mem (←ii i) (s.reg j)})
  | .realBin op i j k =>
    let a ←rr j; let b ←rr k
    if op=3 ∧ b=0 then none else put 1 i (.scalar (match op.val with | 0=>a+b | 1=>a-b | 2=>a*b | _=>a/b))
  | .realUnary op i j =>
    let a ←rr j
    if (op=0 ∧ a<0) ∨ (op=2 ∧ a≤0) then none else
      put 1 i (.scalar (match op.val with | 0=>Real.sqrt a | 1=>Real.exp a | _=>Real.log a))
  | .indexBin op i j k =>
    let a ←ii j; let b ←ii k
    if 3≤op.val ∧ b=0 then none else put 1 i (.index (match op.val with
      | 0=>a+b | 1=>a-b | 2=>a*b | 3=>a/b | _=>a%b))
  | .realLt i j l => jump ((←rr i)<(←rr j)) l
  | .indexLt i j l => jump ((←ii i)<(←ii j)) l
  | .jump l => jump true l
  | .distance i j k => put geometry i (.scalar (dist (←pt j) (←pt k)))
  | .inner i j k =>
    let (x,u) ←vv j; let (y,v) ←vv k
    if x=y then put geometry i (.scalar (inner G x u v)) else none
  | .linear i a j b k =>
    let (x,u) ←vv j; let (y,v) ←vv k; let α ←rr a; let β ←rr b
    if x=y then put geometry i (.tangent x (α•u+β•v)) else none
  | .linearRegisters i j args =>
    let x ←pt j
    let terms ← args.mapM fun (w,u) => do
      let α ←rr w
      let (y,v) ←vv u
      guard (x = y)
      return α • v
    put geometry i (.tangent x terms.sum)
  | .linearList i j a b k =>
    let x ←pt j; let wa ←ii a; let va ←ii b; let len ←ii k
    guard (0≤len)
    let terms ← (List.range len.toNat).mapM (fun h => do
      let .scalar c := s.mem (wa+h) | none
      let .tangent y v := s.mem (va+h) | none
      guard (x=y)
      return c•v)
    put (geometry+2*len.toNat) i (.tangent x terms.sum)
  | .exp i j => let (x,u) ←vv j; put geometry i (.point (O.exp x u))
  | .log i j k =>
    let x ←pt j; let y ←pt k
    if x∈D ∧ y∈D then put geometry i (.tangent x (O.log x y)) else none
  | .transport i j k =>
    let (x,u) ←vv j; let (y,v) ←vv k
    if x=y then put geometry i (.tangent (O.exp x u) (O.move x u v)) else none
  | .objective j val grad =>
    let x ←pt j
    if x∈D then some (.request x (fun z g=>{next with reg:=Function.update (Function.update s.reg val (.scalar z)) grad (.tangent x g)})) else none
  | .returnPoint j => some (.done (←pt j))

def subgradient (D : Set M) (G : Atlas M d) (O : Primitives M d) (f : M→ℝ) (x : M) (g : E d) :=
  ∀ y∈D, f x + inner G x g (O.log x y)≤f y
def solves (D : Set M) (G : Atlas M d) (O : Primitives M d) (f : M→ℝ) (P : List Instr) (slack : ℝ)
    (overhead : Nat) : Nat → Nat → Nat → State M d → Prop
  | 0,_,_,_ => False
  | fuel+1,q,h,s => match instruction G D O P s with
    | none => False
    | some (.done x) => 1≤h ∧ x∈D ∧ ∀ y∈D, f x≤f y+slack
    | some (.next cost z) => cost≤h ∧ solves D G O f P slack overhead fuel q (h-cost) z
    | some (.request x resume) => x∈D ∧ 0<q ∧ ∀ g, subgradient D G O f x g →
        solves D G O f P slack overhead fuel (q-1) overhead (resume (f x) g)
/-- The algorithm only observes the restriction of the objective to the promised ball,
including after an adversary chooses different valid replies on repeated queries. -/
theorem subgradient_congr {D : Set M} {G : Atlas M d} {O : Primitives M d}
    {f h : M → ℝ} (agree : Set.EqOn f h D) {x : M} (hx : x ∈ D) (g : E d) :
    subgradient D G O f x g ↔ subgradient D G O h x g := by
  unfold subgradient
  constructor <;> intro good y hy <;> specialize good y hy
  · simpa only [← agree hx, ← agree hy] using good
  · simpa only [agree hx, agree hy] using good

/-- All clocked executions, including failure and adversarial subgradient branches,
depend only on values on the promised domain. This is an iff, also usable negatively. -/
theorem solves_congr {D : Set M} {G : Atlas M d} {O : Primitives M d}
    {f h : M → ℝ} (agree : Set.EqOn f h D) (P : List Instr) (ε : ℝ) (B : ℕ)
    (fuel q overhead : ℕ) (s : State M d) :
    solves D G O f P ε B fuel q overhead s ↔ solves D G O h P ε B fuel q overhead s := by
  induction fuel generalizing q overhead s with
  | zero => rfl
  | succ fuel ih =>
    simp only [solves]
    cases he : instruction G D O P s with
    | none => exact Iff.rfl
    | some e =>
      cases e with
      | done x =>
        constructor <;> rintro ⟨ht,hx,ho⟩ <;> refine ⟨ht,hx,fun y hy => ?_⟩
        · simpa only [← agree hx, ← agree hy] using ho y hy
        · simpa only [agree hx, agree hy] using ho y hy
      | next cost z => exact and_congr_right fun _ => ih _ _ _
      | request x resume =>
        apply and_congr_right
        intro hx
        apply and_congr_right
        intro _
        apply forall_congr'
        intro g
        rw [subgradient_congr agree hx g, agree hx]
        exact imp_congr_right fun _ => ih _ _ _

/-- Extend a ball objective without revealing any off-domain values. -/
def extendObjective (D : Set M) (f : D → ℝ) (x : M) : ℝ :=
  if hx : x ∈ D then f ⟨x,hx⟩ else 0

omit [MetricSpace M] in
@[simp] theorem extendObjective_on (D : Set M) (f : D → ℝ) (x : D) :
    extendObjective D f x = f x := by simp [extendObjective, x.property]

def start (x : M) (r L K ε : ℝ) (basis : Fin d → E d) : State M d :=
  ⟨0,(fun i=>match i with
    | 0=>.index d | 1=>.scalar r | 2=>.scalar L | 3=>.scalar K | 4=>.scalar ε | 5=>.point x | _=>.empty),
   fun i=>if h : 0 ≤ i ∧ i.toNat < d then .tangent x (basis ⟨i.toNat,h.2⟩) else .empty⟩

def tcs0722 := ∃ (P : List Instr) (C a b : ℝ), 0<C ∧ 0<a ∧ 0<b ∧
  ∀ (d : Nat) (M : Type) [MetricSpace M] [CompleteSpace M] [ConnectedSpace M] [SecondCountableTopology M]
    (G : Atlas M d) (x₀ : M) (r L K ε : ℝ) (basis : Fin d → E d) (O : Primitives M d),
    1≤d → 0<r → 0<L → 0≤K → 0<ε → ε≤1/2 →
    tensorRules G → lengthMetric G → boundedCurvature G K →
    (∀ i j, inner G x₀ (basis i) (basis j) = if i=j then 1 else 0) →
    let D:=Metric.closedBall x₀ r
    stronglyConvex G D → faithful G D O → ∀ objective : D → ℝ,
    let f := extendObjective D objective
    (∀ x∈D, ∀ y∈D, |f x-f y|≤L*dist x y) →
    (∀ x∈D, ∀ y∈D, ∀ c, minimizing G x y c → ∀ t∈unitI, f (c t)≤(1-t)*f x+t*f y) →
    (∀ x∈D, ∃ g, subgradient D G O f x g) →
    let zeta:=if K=0 then 1 else r*Real.sqrt K/Real.tanh (r*Real.sqrt K)
    let Q:=⌊C*((d:ℝ)+zeta)^a * ⌈Real.log (2/ε)⌉₊⌋₊
    let H:=⌊C*((d:ℝ)+zeta)^b⌋₊
    solves D G O f P (ε*L*r) H ((Q+1)*(H+1)+1) Q H (start x₀ r L K ε basis)
end
end TCS500.Full.B.Riemannian
end


/-- The TCS-0722 predicate from this collection of definitions. -/
noncomputable def TCS500_B_Riemannian := @TCS500.Full.B.Riemannian.tcs0722


