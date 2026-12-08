-- Prove2me | Definitions.hex_85.hex_75.Def_TCS500_B_OracleGeometry
-- name    : TCS500_B_OracleGeometry
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:40.24288+00:00
-- url     : https://prove2.me/theorems/857502c0-71d6-5972-8519-14800f2d16ca
-- title:
--   TCS500 · Matroid oracles, polyhedra and knot diagrams
-- statement:
--   Defines approximation from matroid queries, polyhedral models and finite knot diagrams.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0381, TCS-0406, TCS-0416, TCS-5407, TCS-6528, TCS-7006, TCS-7184.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Polyhedra.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/MatroidOracle.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/KnotDiagrams.lean

import Definitions.hex_b0.hex_77.Def_TCS500_B_Numerical
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Defs

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupB/Polyhedra.lean -/
section
namespace Atlas500.B
open scoped BigOperators
noncomputable section
open Classical

def noncol {d} (x y z : Vec d) := ¬∃ a b : ℝ, a+b = 1 ∧ z = a • x + b • y

def facet (P F : Set (Vec 3)) := ∃ a : Vec 3, a≠0 ∧ ∃ b : ℝ, (∀ x∈P, dot a x ≤ b) ∧
  F = {x ∈ P | dot a x=b} ∧ ∃ x ∈ F, ∃ y ∈ F, ∃ z ∈ F, x≠y ∧ noncol x y z

def tcs0406 : Prop := ∀ V : Finset (Vec 3), let P := convexHull ℝ (V:Set (Vec 3))
  (interior P).Nonempty → ∀ n : ℕ, ∀ fs : Fin n → Set (Vec 3), Function.Injective fs →
  (∀ F, facet P F ↔ ∃ i, fs i=F) → ∃ g : Fin n → Vec 3 → Vec 2,
    (∀ i, ∀ x ∈ fs i, ∀ y ∈ fs i, distanceE (g i x) (g i y)=distanceE x y) ∧
    (∀ i j, i≠j → Disjoint (interior (g i '' fs i)) (interior (g j '' fs j))) ∧
    let glued := fun i j => i≠j ∧ (∃ x ∈ fs i ∩ fs j, ∃ y ∈ fs i ∩ fs j, x≠y) ∧ ∀ z ∈ fs i ∩ fs j, g i z=g j z
    ∀ i j, Relation.ReflTransGen glued i j

def geomHull {d} (V : Finset (Vec d)) := convexHull ℝ (V : Set (Vec d))
abbrev Tets := Finset (Finset (Vec 3))
def tetrahedralizes (P : Finset (Vec 3)) (T : Tets) :=
  (∀ S ∈ T, S.card=4 ∧ S ⊆ P) ∧ (∀ p ∈ P, ∃ S ∈ T, p ∈ S) ∧
  (∀ x, x∈geomHull P ↔ ∃ S ∈ T, x∈geomHull S) ∧
  ∀ A ∈ T, ∀ B ∈ T, geomHull A ∩ geomHull B = geomHull (A∩B)

def flip23 (T U : Tets) := ∃ A B : Finset (Vec 3), A.card=2 ∧ B.card=3 ∧ Disjoint A B ∧
  let blocks := fun (S : Finset (Vec 3)) => S.image (fun p => (A∪B).erase p)
  blocks A ⊆ T ∧ Disjoint (blocks B) T ∧ U=(T\blocks A) ∪ blocks B

def tcs0381 : Prop := ∀ P : Finset (Vec 3), P.card ≥ 4 →
  (∀ S ∈ P.powerset, S.card=4 → ¬∃ a : Vec 3, a≠0 ∧ ∃ r, ∀ x ∈ S, dot a x=r) →
  ∀ T U, tetrahedralizes P T → tetrahedralizes P U →
    Relation.ReflTransGen (fun C D => tetrahedralizes P C ∧ tetrahedralizes P D ∧ (flip23 C D ∨ flip23 D C)) T U

def cycleRel {n} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :=
  ∃ i j : Fin n, j.val=(i.val+1)%n ∧ ((a=σ i ∧ b=σ j) ∨ (b=σ i ∧ a=σ j))
def polygonLang (w : Word) : Prop := ∃ (n : ℕ) (E : Graph n) (σ : Equiv.Perm (Fin n)),
  3 ≤ n ∧ graphSimple E ∧ w=tuple [encNat n,(List.ofFn (fun i => List.ofFn (E i))).flatten,vector (fun j : Fin n => encNat j.val) σ] ∧
  ∃ p : Fin n → Vec 2, drawing (cycleRel σ) p ∧
  let curve := {x : Vec 2 | ∃ i j, cycleRel σ i j ∧ seg (p i) (p j) x}
  let region := fun x => x∈curve ∨ ∃ R : ℝ, ∀ y ∈ connectedComponentIn curveᶜ x, lengthE y ≤ R
  ∀ i j, E i j=true ↔ i≠j ∧ ∀ x, seg (p i) (p j) x → region x

def tcs0416 : Prop := InP polygonLang

def boxUnionVol {n d} (lo hi : Fin n → Vec d) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
    (-1:ℝ)^(s.card+1) * ∏ j : Fin d, max 0 (sInf ((fun i => hi i j) '' (s:Set (Fin n))) - sSup ((fun i => lo i j) '' (s:Set (Fin n))))

def tcs7184 (guess : ℕ → ℝ) : Prop := ∀ d ≥ 3, |guess d - sInf {a : ℝ | 0≤a ∧
  ∃ (P : List ArithmeticMachine.Instruction) (C : ℝ) (N w : ℕ), 1 ≤ N ∧ 0 < w ∧ 0<C ∧
  (∀ n : ℕ, ∀ lo hi : Fin n → Vec d, (∀ i j, lo i j ≤ hi i j) →
    ∃ t : ℕ, ArithmeticMachine.deterministic ⟨.algebraic, .sized w false true, false, false⟩ P n ((n:ℝ)::(rlist lo++rlist hi)) t=some [boxUnionVol lo hi] ∧ (n≥N → (t:ℝ) ≤ C*(n:ℝ)^a))}| ≤ 1/100

def tcs7006 : Prop := ∃ C : ℝ, 1≤C ∧ ∀ n d : ℕ, 1≤d → d≤n → ∀ ε δ : ℝ, 0<ε → ε≤1/3 → 0<δ → δ≤1/3 →
  ∃ m : ℕ, 1≤m ∧ m≤⌈C*(d+Real.log (1/δ))/ε^2⌉₊ ∧
  ∃ μ : MeasureTheory.Measure (Entries m n ℝ), μ Set.univ=1 ∧
  μ.real {A | ∀ j, (Finset.univ.filter (fun r => A r j ≠ 0)).card ≤ ⌈C*Real.log (d/δ)/ε⌉₊}=1 ∧
  ∀ B : Entries n d ℝ, (Function.Injective (fun x : Vec d => fun i => ∑ j, B i j*x j)) →
    μ.real {A | ∀ x : Vec d, let y := fun t => ∑ j, B t j*x j
                            let z := fun t => ∑ j, A t j*y j
                            (1-ε)*lengthE y ≤ lengthE z ∧ lengthE z ≤ (1+ε)*lengthE y} ≥ 1-δ
end
end Atlas500.B
end


/- Source: Atlas500/GroupB/MatroidOracle.lean -/
section
namespace Atlas500.B.MatroidOracle
open scoped BigOperators
noncomputable section
open Classical

/-- A program mentions finitely many tape numbers. Tape 0 initially contains n in
binary, tape 1 holds incidence queries. Real and bit heads move one cell per step. -/
inductive Op where
  | halt | jump (pc : Nat)
  | moveBit (t : Nat) (dir : Move) | moveReal (t : Nat) (dir : Move)
  | write (t : Nat) (v : Option Bool) | test (t blank no yes : Nat)
  | coin (t : Nat) | emit (v : Bool)
  | lit (t : Nat) (q : ℚ) | copy (dst src : Nat)
  | arith (dst x y : Nat) (a : Arith) | lt (x y yes no : Nat)
  | value (dst : Nat) | indep (dst : Nat)

structure State where
  pc : Nat := 0
  bh : Nat → Int := fun _ => 0
  rh : Nat → Int := fun _ => 0
  bits : Nat → Int → Option Bool := fun _ _ => none
  reals : Nat → Int → ℝ := fun _ _ => 0
  output : Word := []

def shift (z : Int) : Move → Int
  | .left => z-1 | .right => z+1 | .stay => z

def initial (n : Nat) : State :=
  let input := (List.range (n.log2+1)).reverse.map n.testBit
  {bits := fun tape z => if tape=0 ∧ 0≤z then input[z.toNat]? else none}

/-- Query tapes contain one contiguous incidence vector at the origin.
Invalid division and malformed queries cannot lead to a successful return. -/
def run {n} (P : List Op) (f : Finset (Fin n) → ℝ) (I : Finset (Fin n) → Prop) :
    Nat → (Nat → Bool) → State → Option Word
  | 0, _, _ => none
  | k+1, coins, s =>
    let step := run P f I k (fun j => coins (j+1))
    let next := {s with pc := s.pc+1}
    let rd := fun t => s.reals t (s.rh t)
    let wr := fun t x => step {next with reals := Function.update s.reals t (Function.update (s.reals t) (s.rh t) x)}
    let wb := fun t x => step {next with bits := Function.update s.bits t (Function.update (s.bits t) (s.bh t) x)}
    let query := Finset.univ.filter (fun i : Fin n => s.bits 1 i.val=some true)
    let valid := ∀ z : Int, (s.bits 1 z).isSome=true ↔ 0≤z ∧ z<n
    match P[s.pc]? with
    | none => none | some .halt => some s.output.reverse
    | some (.jump i) => step {s with pc := i}
    | some (.moveBit t dir) => step {next with bh := Function.update s.bh t (shift (s.bh t) dir)}
    | some (.moveReal t dir) => step {next with rh := Function.update s.rh t (shift (s.rh t) dir)}
    | some (.test t blank no yes) => step {s with pc := match s.bits t (s.bh t) with
        | none => blank | some false => no | some true => yes}
    | some (.write t v) => wb t v | some (.coin t) => wb t (some (coins 0))
    | some (.emit v) => step {next with output := v::s.output}
    | some (.lit t q) => wr t (q:ℝ) | some (.copy t u) => wr t (rd u)
    | some (.lt x y yes no) => step {s with pc := if rd x < rd y then yes else no}
    | some (.arith d x y a) => match a with
      | .plus => wr d (rd x+rd y) | .minus => wr d (rd x-rd y)
      | .times => wr d (rd x*rd y) | .divide => if rd y=0 then none else wr d (rd x/rd y)
    | some (.value t) => if valid then wr t (f query) else none
    | some (.indep t) => if valid then wb t (some (decide (I query))) else none

/-- The same finite program and clock must be feasible for every instance and tape. -/
def ratio (a : ℝ) : Prop := ∃ (P : List Op) (C k : Nat), 1≤C ∧ ∀ n : Nat,
  ∀ (f : Finset (Fin n) → ℝ) (I : Finset (Fin n) → Prop),
  submodular f → (∀ S, 0≤f S) → matroidInd I →
  let T := polyBound C k n
  ∃ out : Cube T → Finset (Fin n),
    (∀ coins, I (out coins) ∧ run P f I T (fun j => if h : j<T then coins ⟨j,h⟩ else false)
       (initial n) = some (List.ofFn fun i => decide (i∈out coins))) ∧
    ∀ S, I S → a*f S ≤ (∑ coins, f (out coins))/(2:ℝ)^T

def optimum : ℝ := sSup {a : ℝ | 0≤a ∧ a≤1 ∧ ratio a}

def approximation (answer : ℝ) : Prop := |answer - optimum| ≤ 1/100

/-- The alternative interval certificate offered on the card implies the
primary submission criterion at its midpoint. -/
theorem approximation_of_interval (l u : ℝ) (low : l ≤ optimum)
    (high : optimum ≤ u) (width : u-l ≤ 1/50) :
    approximation ((l+u)/2) := by
  unfold approximation
  apply abs_le.mpr
  constructor <;> linarith
end
end Atlas500.B.MatroidOracle
end


/- Source: Atlas500/GroupB/KnotDiagrams.lean -/
section
namespace Atlas500.B.KnotDiagrams
noncomputable section
open Classical

abbrev Dart (n : Nat) := Fin n × Fin 4
def opposite {n} (h : Dart n) : Dart n := (h.1, ⟨(h.2.val+2)%4, by omega⟩)
structure Diagram (n : Nat) where
  partner : Dart n → Dart n
  verticalOver : Fin n → Bool
  outer : Dart n

def oneComponent {n} (D : Diagram n) := (∀ h, D.partner (D.partner h) = h ∧ D.partner h ≠ h) ∧
  ∀ h k, Relation.ReflTransGen (fun a b => D.partner a=b ∨ opposite a=b) h k

/-- Port numbers are the given cyclic order at each crossing. Each pair is written
twice, once at each endpoint. The designated outer face is named by a boundary dart. -/
def code {n} (D : Diagram n) : Word :=
  let dart := fun (h : Dart n) => tuple [encNat h.1.val,encNat h.2.val]
  true :: tuple [encNat n, (List.finRange n).flatMap (fun v =>
    (List.finRange 4).flatMap fun i => dart (D.partner (v,i))),
    List.ofFn D.verticalOver, dart D.outer]

def proj (x : Vec 3) : Vec 2 := fun i => x i.castSucc
def axis (i : Fin 4) : Vec 2 := fun j =>
  if j.val=0 then (if i.val=0 then 1 else if i.val=2 then -1 else 0)
  else (if i.val=1 then 1 else if i.val=3 then -1 else 0)

/-- A computationally unbounded geometric realization defines the correct answer.
Only the finite rotation system, pairings, overcrossings and face enter the machine. -/
structure Drawing {n} (D : Diagram n) where
  vertex : Fin n → Vec 2
  path : Dart n → ℝ → Vec 3
  embeddedVertices : Function.Injective vertex
  reversePath : ∀ h t, t∈Set.Icc (0:ℝ) 1 → path (D.partner h) t=path h (1-t)
  endpoints : ∀ h, proj (path h 0)=vertex h.1 ∧
    (path h 0) 2 = (if (decide (h.2.val%2=1))=D.verticalOver h.1 then 1 else 0)
  segments : ∀ h, ∃ m : Nat, 0<m ∧ ∀ i : Fin m, ∀ t : ℝ, t∈Set.Icc (0:ℝ) 1 →
    path h ((i.val+t)/m) = (1-t) • path h (i.val/(m:ℝ)) + t • path h ((i.val+1:ℝ)/m)
  ports : ∀ h, ∃ r : ℝ, 0<r ∧ ∀ t : ℝ, 0<t → t<r → t<1 →
    ∃ s : ℝ, 0<s ∧ proj (path h t)=vertex h.1+s • axis h.2
  noInteriorVertex : ∀ h t, t∈Set.Ioo (0:ℝ) 1 → ∀ v, proj (path h t) ≠ vertex v
  disjointEdges : ∀ h k s t, s∈Set.Ioo (0:ℝ) 1 → t∈Set.Ioo (0:ℝ) 1 →
    proj (path h s)=proj (path k t) → (h=k ∧ s=t) ∨ (k=D.partner h ∧ s=1-t)

def image {n} {D : Diagram n} (G : Drawing D) : Set (Vec 3) :=
  {x | ∃ h t, t∈Set.Icc (0:ℝ) 1 ∧ x=G.path h t}

/-- The dart names the sector immediately counterclockwise from its initial port. -/
def isOuter {n} {D : Diagram n} (G : Drawing D) : Prop :=
  let h := D.outer
  let next : Fin 4 := ⟨(h.2.val+1)%4, by omega⟩
  let complement := (proj '' image G)ᶜ
  ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
    let p := G.vertex h.1 + t • (axis h.2 + axis next)
    p ∈ complement ∧ ∀ R : ℝ, ∃ y ∈ connectedComponentIn complement p, R < lengthE y

/-- The ambient space is the one-point compactification of three-space. The
isotopy is free to move infinity, just as in the formulation using S³. -/
def sphereIsotopy (K L : Set (Vec 3)) : Prop :=
  let X := OnePoint (Vec 3)
  ∃ H : Set.Icc (0:ℝ) 1 → X → X, Continuous (Function.uncurry H) ∧
    (∀ t, ∃ e : X ≃ₜ X, ∀ p, H t p = e p) ∧ (∀ p, H ⟨0,by norm_num⟩ p = p) ∧
    H ⟨1,by norm_num⟩ '' ((fun z : Vec 3 => (z : OnePoint (Vec 3))) '' K) =
      ((fun z : Vec 3 => (z : OnePoint (Vec 3))) '' L)

/-- A crossing-free code and the combinatorial encoding of each nonempty diagram.
On the sphere the chosen face changes the planar chart and preserves knot type. -/
def unknotInP : Prop := ∃ (M : TM) (C k : Nat), 0<C ∧ 0<k ∧
  det M [false] (polyBound C k 1)=some [true] ∧
  ∀ n, 0<n → ∀ D : Diagram n, oneComponent D → ∀ G : Drawing D, isOuter G →
    let w := code D
    ∃ b : Bool, det M w (polyBound C k w.length)=some [b] ∧
      (b=true ↔ sphereIsotopy (image G) {x | x 2=0 ∧ x 0^2+x 1^2=1})

end
end Atlas500.B.KnotDiagrams
end


/-- The TCS-6528 predicate from this collection of definitions. -/
noncomputable def TCS500_B_OracleGeometry := @Atlas500.B.KnotDiagrams.unknotInP


