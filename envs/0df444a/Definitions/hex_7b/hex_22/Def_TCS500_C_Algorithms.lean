-- Prove2me | Definitions.hex_7b.hex_22.Def_TCS500_C_Algorithms
-- name    : TCS500_C_Algorithms
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:15.131416+00:00
-- url     : https://prove2.me/theorems/7b22d8d3-221d-5d02-85f8-a8ee549efd6d
-- title:
--   TCS500 · Reversible, streaming and interactive computation
-- statement:
--   Defines reversible, streaming and interactive algorithms, lattice measures, circuit predicates and unbounded real computation.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0805, TCS-2861, TCS-6503, TCS-6597, TCS-6654, TCS-6668, TCS-6683, TCS-6693, TCS-6731, TCS-7086, TCS-7159, TCS-7181, TCS-7256, TCS-7378, TCS-7379, TCS-7478, TCS-7485.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Reversible.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Structure.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/MoreCircuits.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Lattice.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Interactive.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Streams.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/UnboundedReal.lean

import Definitions.hex_d0.hex_5e.Def_TCS500_B_Arithmetic
import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupC/Reversible.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section
/-- All configurations, including unreachable ones. The first two tapes have fixed
external roles; extra unused tapes or symbols can be added at constant overhead. -/
structure RTM where
  q : ℕ
  g : ℕ
  t : ℕ
  table : Fin (q+1) → (Fin (t+2) → Fin (g+5)) →
    Option (Fin (q+1) × (Fin (t+2) → Fin (g+5)) × (Fin (t+2) → Motion))
structure RTape (M : RTM) where
  q : Fin (M.q+1)
  heads : Fin (M.t+2) → ℤ
  contents : Fin (M.t+2) → ℤ → Fin (M.g+5)
def rUnaryMove : Motion → ℕ | .left => 0 | .stay => 1 | .right => 2
def allScans (t g : ℕ) : List (List ℕ) :=
  (List.range t).foldr (fun _ xs => (List.range g).flatMap (fun a => xs.map (a::·))) [[]]
def RTM.enc (M : RTM) :=
  codeNat M.q++codeNat M.g++codeNat M.t++
  (List.ofFn fun i : Fin (M.q+1) => (allScans (M.t+2) (M.g+5)).flatMap (fun l =>
    let scan (j : Fin (M.t+2)) : Fin (M.g+5) := ⟨l.getD j.val 0 % (M.g+5),Nat.mod_lt _ (by omega)⟩
    match M.table i scan with | none => [false] | some (q,wr,mv) => true::(codeNat q.val++
      (List.ofFn fun a => codeNat (wr a).val++codeNat (rUnaryMove (mv a))).flatten))).flatten
def RTM.next (M : RTM) (s : RTape M) : Option (RTape M) := do
  let (q,wr,mv) ← M.table s.q (fun i => s.contents i (s.heads i))
  return ⟨q,fun i => shift (s.heads i) (mv i),fun i => Function.update (s.contents i) (s.heads i) (wr i)⟩
def tapeWord {M : RTM} (x : Bits) (p : ℤ) : Fin (M.g+5) :=
  if p < 0 then 0 else if p=0 then 3 else if p=(x.length+1:ℕ) then 4 else
  match x[p.toNat-1]? with | some true => 2 | some false => 1 | none => 0
def rtStart (M : RTM) (x : Bits) : RTape M :=
  ⟨0,fun _ => 0,fun i p => if i=0 then tapeWord x p else 0⟩
def RTM.atTime (M : RTM) (x : Bits) : ℕ → Option (RTape M)
  | 0 => some (rtStart M x)
  | n+1 => (M.atTime x n).bind M.next
def RTM.halts (M : RTM) (x : Bits) (t : ℕ) (s : RTape M) := M.atTime x t=some s ∧ M.next s=none
def RTM.used (M : RTM) (x : Bits) (t : ℕ) : ℕ :=
  ∑ i : Fin (M.t+2), ((if i=0 then (Finset.range (x.length+2)).image Int.ofNat else ∅) ∪
    ((List.range (t+1)).filterMap (fun j => (M.atTime x j).map (fun s => s.heads i))).toFinset).card
def RTM.valid (M : RTM) := ∀ x t s, M.halts x t s → ∃ y, ∀ p, s.contents 0 p=tapeWord y p
def RTM.reversible (M : RTM) := ∀ a b c, M.next a=some c → M.next b=some c → a=b
def TCS7256 : Prop := ∃ compiler, Computed compiler ∧ ∀ M : RTM, M.valid →
  ∃ (R : RTM) (c d : ℕ), compiler M.enc=R.enc ∧ R.reversible ∧ 1 ≤ c ∧ 1 ≤ d ∧
  ∀ x, ((∃ t s, M.halts x t s) ↔ ∃ t s, R.halts x t s) ∧
    ∀ t s y, M.halts x t s → (∀ p, s.contents 0 p=tapeWord y p) →
    ∃ u a, R.halts x u a ∧ (∀ p, a.contents 0 p=tapeWord x p ∧ a.contents 1 p=tapeWord y p) ∧
    (∀ i, 2 ≤ i.val → ∀ p, a.contents i p=0) ∧ R.used x u ≤ c*M.used x t ∧
    max 1 (max x.length u) ≤ c*(max 1 (max x.length t))^d
end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Structure.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section
/-- Labels outside the support are irrelevant. Edges always have both endpoints in the support. -/
inductive CW {n k : ℕ} : Subsets n → (Fin n → Fin k) → (Fin n → Fin n → Prop) → Prop
  | vertex (u : Fin n) (lab : Fin n → Fin k) : CW {u} lab (fun _ _ => False)
  | mix {S T f g P Q} : CW S f P → CW T g Q → Disjoint S T →
    CW (S ∪ T) (fun v => if v ∈ S then f v else g v) (fun u v => P u v ∨ Q u v)
  | recolor {S f P} (i j : Fin k) : CW S f P → CW S (fun v => if f v = i then j else f v) P
  | connect {S f P} (i j : Fin k) : i ≠ j → CW S f P → CW S f (fun u v =>
      P u v ∨ (u ∈ S ∧ v ∈ S ∧ (f u = i ∧ f v = j ∨ f u = j ∧ f v = i)))

def widthAtMost {n : ℕ} (G : Graph n) (k : ℕ) :=
  n = 0 ∨ ∃ f : Fin n → Fin k, CW Finset.univ f G.Adj
def TCS7181 : Prop := ∀ k, 1 ≤ k → P (fun x => ∃ (n : ℕ) (G : Graph n),
  graphBits G = x ∧ widthAtMost G k)

inductive MSO where
  | eqv (i j : ℕ) | adj (i j : ℕ) | mem (i j : ℕ)
  | neg (p : MSO) | conj (p q : MSO) | exV (p : MSO) | exS (p : MSO)
def MSO.closed (v s : ℕ) : MSO → Prop
  | .eqv i j | .adj i j => i < v ∧ j < v
  | .mem i j => i < v ∧ j < s
  | .neg p => p.closed v s
  | .conj p q => p.closed v s ∧ q.closed v s
  | .exV p => p.closed (v+1) s
  | .exS p => p.closed v (s+1)
def MSO.enc : MSO → Bits
  | .eqv i j => codeNat 0 ++ codeNat i ++ codeNat j
  | .adj i j => codeNat 1 ++ codeNat i ++ codeNat j
  | .mem i j => codeNat 2 ++ codeNat i ++ codeNat j
  | .neg p => codeNat 3 ++ p.enc
  | .conj p q => codeNat 4 ++ p.enc ++ q.enc
  | .exV p => codeNat 5 ++ p.enc
  | .exS p => codeNat 6 ++ p.enc
def MSO.holds {n} (G : Graph n) : MSO → List (Fin n) → List (Subsets n) → Prop
  | .eqv i j, v, _ => v[i]? = v[j]?
  | .adj i j, v, _ => ∃ a b, v[i]? = some a ∧ v[j]? = some b ∧ G.Adj a b
  | .mem i j, v, s => ∃ a b, v[i]? = some a ∧ s[j]? = some b ∧ a ∈ b
  | .neg p, v,s => ¬ p.holds G v s
  | .conj p q,v,s => p.holds G v s ∧ q.holds G v s
  | .exV p,v,s => ∃ a, p.holds G (a::v) s
  | .exS p,v,s => ∃ a, p.holds G v (a::s)

def TCS6654 : Prop := ∀ K : (n : ℕ) → Graph n → Prop,
  (∀ n m (G : Graph n) (H : Graph m), Nonempty (G ≃g H) → (K n G ↔ K m H)) →
  Recursive (fun x => ∃ p : MSO, p.enc = x ∧ p.closed 0 0 ∧
    ∃ (n : ℕ) (G : Graph n), K n G ∧ p.holds G [] []) →
  ∃ k, 1 ≤ k ∧ ∀ n (G : Graph n), K n G → widthAtMost G k

def connectedSet {n} (G : Graph n) (S : Subsets n) :=
  S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ G.Adj x y) a b
def decomposition {n m} (G : Graph n) (T : Graph m) (bag : Fin m → Subsets n) := by
  classical exact tree T ∧ (∀ u, connectedSet T (Finset.univ.filter (fun i => u ∈ bag i))) ∧
    ∀ u v, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
def treewidthBelow {n} (G : Graph n) (t : ℕ) := ∃ (m : ℕ) (T : Graph m) (bag : Fin m → Subsets n),
  0 < m ∧ decomposition G T bag ∧ ∀ i, (bag i).card ≤ t
def gridMinor {n} (G : Graph n) (r : ℕ) := ∃ B : Fin r × Fin r → Subsets n,
  (∀ i, connectedSet G (B i)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
  ∀ i j : Fin r × Fin r, (i.1.val-j.1.val) + (j.1.val-i.1.val) + (i.2.val-j.2.val) + (j.2.val-i.2.val) = 1 →
    ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v
def gridThreshold (r : ℕ) := sInf {t : ℕ | ∀ n (G : Graph n), ¬ treewidthBelow G t → gridMinor G r}
def TCS6683 (answer : ℝ) : Prop :=
  |answer - sInf {e : ℝ | 0 ≤ e ∧ ∃ (C : ℝ) (N : ℕ), 0 < C ∧
    ∀ r ≥ max 2 N, gridThreshold r ≤ C*(r:ℝ)^e}| ≤ 1/100
end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/MoreCircuits.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section
inductive Op where | conj | disj | neg | parity deriving DecidableEq
structure WireGate where
  kind : Op
  preds : List ℕ
def evalG (L : List WireGate) (start : Bits) := L.foldl (fun xs g =>
  let args := g.preds.map (fun j => xs.getD j false)
  xs ++ [match g.kind with | .conj => args.all id | .disj => args.any id | .neg => !(args.getD 0 false) | .parity => args.count true % 2 = 1]) start
def validG (initial : ℕ) (L : List WireGate) (o : ℕ) :=
  o < initial+L.length ∧ ∀ i : Fin L.length, ∀ j ∈ L[i.val].preds, j < initial+i.val
def depthG (tally : WireGate → ℕ) (initial : ℕ) (L : List WireGate) (o : ℕ) :=
  (L.foldl (fun prev g => prev ++ [tally g + (g.preds.map fun j => prev.getD j 0).foldl max 0])
    (List.replicate initial 0)).getD o 0
/-- Only paths from an input literal or free constant contribute to this card's
depth. A cone consisting entirely of nullary computation gates has no such path. -/
def inputPathDepth (initial : ℕ) (L : List WireGate) (output : ℕ) : ℕ :=
  let levels := L.foldl (fun levels g =>
    let reachable := g.preds.filterMap fun j => levels.getD j none
    levels ++ [reachable.foldl (fun best h => some (max (best.getD 0) (h+1))) none])
    (List.replicate initial (some 0))
  (levels.getD output none).getD 0

def generatorCircuit {n} (L : List WireGate) (o : ℕ) (u : Cube n) :=
  (evalG L (List.ofFn u ++ (List.ofFn u).map Bool.not ++ [false,true])).getD o false
def TCS6693 : Prop := ∀ k : ℕ, 1 ≤ k → ∃ (d : ℕ → ℕ) (G : (m : ℕ) → Cube (d m) → Cube m)
    (A B : GeneratorMachine.Machine 1) (c a : ℕ),
    (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m ≥ M, (d m:ℝ) ≤ (m:ℝ)^ε) ∧
    ∀ m ≥ 1, let bound := poly c a (m+2^(d m))
    GeneratorMachine.single A (GeneratorMachine.ones m) bound (GeneratorMachine.bits (bin (d m))) ∧
    (∀ z, GeneratorMachine.single B (GeneratorMachine.fields [GeneratorMachine.ones m,GeneratorMachine.bits (List.ofFn z)])
      bound (GeneratorMachine.bits (List.ofFn (G m z)))) ∧
    ∀ (L : List WireGate) (o : ℕ), validG (2*m+2) L o → (∀ g ∈ L, g.kind ≠ .neg) →
    L.length ≤ m → inputPathDepth (2*m+2) L o ≤ k →
    |avg (fun z => if generatorCircuit L o (G m z) then 1 else 0) -
     avg (fun u : Cube m => if generatorCircuit L o u then 1 else 0)| ≤ 1/4

def pInput (x : Bits) (k : ℕ) := pair x (bin k)
def computableParam (f : ℕ → ℕ) := ∃ F, Computed F ∧ ∀ k, F (bin k) = bin (f k)
def pReduce (R S : Bits → ℕ → Prop) := ∃ (M : TM) (f g : ℕ → ℕ) (d : ℕ),
  Deterministic M ∧ computableParam f ∧ computableParam g ∧ ∀ x k, ∃ y j, j ≤ g k ∧
    writes M (pInput x k) ((f k+1)*((pInput x k).length+1)^d) (pInput y j) ∧ (R x k ↔ S y j)
def wcs (t d : ℕ) (x : Bits) (k : ℕ) := ∃ (n o : ℕ) (L : List WireGate),
  0 < n ∧ validG n L o ∧ (∀ g ∈ L, o ∉ g.preds ∧ g.preds.Nodup ∧
    match g.kind with
    | .neg => g.preds.length=1
    | .conj | .disj => 2 ≤ g.preds.length
    | .parity => False) ∧
    x=satNat n ++ satNat (n+L.length) ++ satNat o ++ L.flatMap (fun g =>
      satNat (match g.kind with | .neg => 1 | .conj => 2 | .disj => 3 | .parity => 4) ++
      satNat g.preds.length ++ g.preds.flatMap satNat) ∧
    depthG (fun _ => 1) n L o ≤ d ∧ depthG (fun g => if 2<g.preds.length then 1 else 0) n L o ≤ t ∧
    ∃ a : Cube n, (List.ofFn a).count true = k ∧ (evalG L (List.ofFn a)).getD o false=true
def wclass (t : ℕ) (L : Bits → ℕ → Prop) := ∃ d ≥ 1, pReduce L (wcs t d)
def TCS6731 : Prop := ∀ t ≥ 1, ∃ L, wclass (t+1) L ∧ ¬wclass t L

inductive RingOp where | add | sub | mul
structure ArithGate where
  op : RingOp
  u : ℕ
  v : ℕ
def productCost (n : ℕ) (budget : ℕ) := ∃ (constants : List ℂ) (gates : List ArithGate)
  (out : Fin n → Fin n → ℕ), gates.length ≤ budget ∧
  (∀ i : Fin gates.length, gates[i.val].u < 2*n*n+constants.length+i.val ∧ gates[i.val].v < 2*n*n+constants.length+i.val) ∧
  (∀ i j, out i j < 2*n*n + constants.length + gates.length) ∧
  ∀ A B : Fin n → Fin n → ℂ, let initialValues :=
    (List.ofFn (fun i => List.ofFn (A i))).flatten ++ (List.ofFn fun i => List.ofFn (B i)).flatten ++ constants
  let values := gates.foldl (fun xs g =>
    let u := xs.getD g.u 0; let v := xs.getD g.v 0
    xs ++ [match g.op with | .add => u+v | .sub => u-v | .mul => u*v]) initialValues
  ∀ i j, values.getD (out i j) 0 = ∑ f, A i f * B f j
def omegaMatrix := sInf {e : ℝ | 0 ≤ e ∧ ∃ (C N : ℕ), ∀ n ≥ max 1 N, productCost n ((C+1)*WordRAM.funds n e)}
def cliqueRate (k : ℕ) : ℝ := by
  classical
  exact sInf {e : ℝ | 0 ≤ e ∧ ∃ (p : WordRAM.Program) (B C : ℕ), 3 ≤ B ∧
    ∀ n ≥ k, ∀ G : Graph n,
    WordRAM.runs p (B*WordRAM.clog (n+2)) ((C+1)*WordRAM.funds n e)
      ((n:ℤ)::((List.ofFn (fun i => List.ofFn (fun j => (decide (G.Adj i j)).toNat))).flatten.map Int.ofNat))
      (WordRAM.yes (k ≤ G.cliqueNum))}
def TCS6597 : Prop :=
  sSup {r : ℝ | ∀ ε : ℝ, 0 < ε → ∃ K, ∀ k ≥ max 3 K, r-ε ≤ cliqueRate k/k} = omegaMatrix/3
end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Lattice.lean -/
section
namespace Atlas500.GroupC
noncomputable section

abbrev Site (L : ℕ) := Fin L × Fin L × Fin L
abbrev Spin (L : ℕ) := Site L → Bool
def gap (x y : ℕ) := (x-y)+(y-x)
def close3 {L} (x y : Site L) := gap x.1.val y.1.val + gap x.2.1.val y.2.1.val + gap x.2.2.val y.2.2.val = 1
def spinEnergy {L} (plus : Bool) (s : Spin L) : ℝ := by
  classical exact (∑ x, ∑ y, if close3 x y then sign (s x)*sign (s y) else 0)/2 +
    if plus then (∑ x, (6-(Finset.univ.filter (close3 x)).card : ℕ)*sign (s x)) else 0
def isingProb {L} (β : ℝ) (plus : Bool) (s : Spin L) :=
  Real.exp (β*spinEnergy plus s)/(∑ x : Spin L, Real.exp (β*spinEnergy plus x))
def mag (β : ℝ) (R : ℕ) : ℝ :=
  let i : Fin (2*R+1) := ⟨R,by omega⟩
  ∑ s, isingProb β true s * sign (s (i,i,i))
def isingCritical := sInf {β : ℝ | 0 ≤ β ∧ 0 < sInf {m : ℝ | ∃ R : ℕ, 1 ≤ R ∧ mag β R=m}}
def isingStep {L} (β : ℝ) (s t : Spin L) : ℝ :=
  (∑ i : Site L, ∑ b : Bool, if Function.update s i b=t then
    isingProb β false t / (∑ b' : Bool, isingProb β false (Function.update s i b')) else 0) / L^3
def TCS6668 : Prop := ∃ a b : ℕ, ∀ L ≥ 1, ∃ t ≤ (a+1)*(L+1)^(b+1),
  ∀ s : Spin L, (∑ x, |markovPower (isingStep isingCritical) t s x - isingProb isingCritical false x|)/2 ≤ 1/4

abbrev Lattice := ℤ × ℤ
def adjacent2 (x y : Lattice) := (x.1-y.1).natAbs+(x.2-y.2).natAbs=1
def independent2 (A : Finset Lattice) := ∀ u ∈ A, ∀ v ∈ A, ¬adjacent2 u v
/-- Atom probabilities on every finite coordinate set, supported on independent occupancies.
Countability plus consistent finite marginals determines the Borel law on the product. -/
structure CylinderLaw where
  mass : Finset Lattice → Finset Lattice → ℝ
  nonnegative : ∀ D A, 0 ≤ mass D A
  invalid : ∀ D A, ¬(A ⊆ D ∧ independent2 A) → mass D A=0
  one : mass ∅ ∅=1
  consistent : ∀ D E, D ⊆ E → ∀ A ∈ D.powerset,
    mass D A = ∑ B ∈ E.powerset.filter (fun B => B ∩ D=A), mass E B
def nearBoundary (D E : Finset Lattice) := ∀ u ∈ D, ∀ v, adjacent2 u v → v ∉ D → v ∈ E
def specifications (activity : ℝ) (μ : CylinderLaw) : Prop := by
  classical
  exact ∀ D E : Finset Lattice, Disjoint D E → nearBoundary D E → ∀ B ∈ E.powerset,
    ∀ A ∈ D.powerset,
    let weight (Z : Finset Lattice) := if independent2 (Z∪B) then activity^Z.card else 0
    μ.mass (D∪E) (A∪B) * (∑ Z ∈ D.powerset, weight Z) = μ.mass E B * weight A
def TCS7485 : Prop := ∃ c : ℝ, 0 < c ∧
  (∀ activity : ℝ, 0 < activity → activity < c → ∃! μ : CylinderLaw, specifications activity μ) ∧
  ∀ activity : ℝ, c < activity → ∃ μ ν : CylinderLaw, specifications activity μ ∧ specifications activity ν ∧ μ ≠ ν

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Interactive.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section

inductive Port where | wait | emit (b : Bool) | queryBit (b : Bool) | submit
structure OracleTM where
  states : ℕ
  alphabet : ℕ
  tapes : ℕ
  step : Fin (states+1) → (Fin (tapes+1) → Fin (alphabet+3)) → Bool → Bool →
    Option (Fin (states+1) × (Fin (tapes+1) → Fin (alphabet+3)) × (Fin (tapes+1) → Motion) × Port)
structure OState (M : OracleTM) where
  q : Fin (M.states+1)
  tape : Fin (M.tapes+1) → ℤ → Fin (M.alphabet+3)
  heads : Fin (M.tapes+1) → ℤ
  pending : Bits
  reply : Bool
  output : Bits
def oStart (M : OracleTM) (x : Bits) : OState M :=
  ⟨0,fun j p => if j=0 ∧ 0 ≤ p then match x[p.toNat]? with
    | some false => 1 | some true => 2 | none => 0 else 0, fun _ => 0,[],false,[]⟩
def oRun (M : OracleTM) (O : Bits → Bool) : (t : ℕ) → Cube t → OState M → Option Bits
  | 0,_,_ => none
  | t+1,r,s => match M.step s.q (fun i => s.tape i (s.heads i)) s.reply (r 0) with
    | none => some s.output.reverse
    | some (q,wr,mv,op) =>
      let z : OState M := ⟨q,fun i => Function.update (s.tape i) (s.heads i) (wr i),
        fun i => shift (s.heads i) (mv i),s.pending,s.reply,s.output⟩
      oRun M O t (fun i => r i.succ) (match op with | .wait => z | .emit b => {z with output:=b::z.output} | .queryBit b => {z with pending:=b::z.pending} | .submit => {z with pending:=[],reply:=O z.pending.reverse})
def TCS2861 : Prop := by
  classical
  exact ∃ (M : OracleTM) (a b : ℕ), ∀ n, 1 ≤ n → ∀ (I : Subsets n → Prop) (p : Fin n → ℚ),
    (matroid I) → let basis (B : Subsets n) := I B ∧ ∀ S, B ⊂ S → ¬I S
    let marg (Q : Subsets n → ℝ) (i : Fin n) := ∑ S ∈ Finset.univ.filter (fun S : Subsets n => i ∈ S), Q S
    (∃ Q, law Q ∧ (∀ S, ¬basis S → Q S=0) ∧ ∀ i, marg Q i=p i) →
    let x := codeNat n++(List.ofFn fun i => ratBits (p i)).flatten
    let O (s : Bits) := decide (∃ S, s=setBits S ∧ I S)
    let doneBy (t : ℕ) := avg (fun r : Cube t => if (oRun M O t r (oStart M x)).isSome then 1 else 0)
    let Q (S : Subsets n) := sSup {v : ℝ | ∃ t, v=avg (fun r : Cube t =>
      if oRun M O t r (oStart M x)=some (setBits S) then 1 else 0)}
    (∀ t, (∑ j ∈ Finset.range t, (1-doneBy j)) ≤ poly a b (n+x.length)) ∧
    (∀ t r y, oRun M O t r (oStart M x)=some y → ∃ S, basis S ∧ setBits S=y) ∧
    (∀ i, marg Q i=p i) ∧ ∀ i (f : Subsets n → ℝ), (∀ A B, A ⊆ B → f A ≤ f B) →
      (∑ S ∈ Finset.univ.filter (fun S : Subsets n => i ∈ S), Q S * f (S.erase i)) ≤
      (p i:ℝ)* ∑ S, Q S*f (S.erase i)

abbrev Interval (n : ℕ) := Fin n × ℕ × ℕ
def generalSchedule {n} (p release : Fin n → ℕ) (S : List (Interval n)) : Prop :=
  let horizon := (List.ofFn release).foldl max 0 + (List.ofFn p).sum
  (∀ z ∈ S, release z.1 ≤ z.2.1 ∧ z.2.1 < z.2.2 ∧ z.2.2 ≤ horizon) ∧
  (∀ t : ℕ, (S.filter (fun z => z.2.1 ≤ t ∧ t < z.2.2)).length ≤ 1) ∧
  ∀ i, ((S.filter (fun z => z.1=i)).map (fun z => z.2.2-z.2.1)).sum=p i
def scheduleCost {n} (F : Fin n → List (ℕ × ℚ)) (S : List (Interval n)) :=
  ∑ i, let t := ((S.filter (fun z => z.1=i)).map (fun z => z.2.2)).foldl max 0
       (((F i).filter (fun z => z.1 ≤ t)).getLast?.map Prod.snd).getD 0
def TCS7478 : Prop := ∃ K : ℝ, 1 ≤ K ∧ detPoly (fun x r =>
  ∀ n (p rel : Fin n → ℕ) (F : Fin n → List (ℕ × ℚ)), (∀ i, 0 < p i) →
    (∀ i, ((F i).head?.map Prod.fst)=some 0 ∧ (F i).Pairwise (fun a b => a.1<b.1 ∧ a.2 ≤ b.2) ∧
      ∀ z ∈ F i, 0 ≤ z.2) →
    x = codeNat n++(List.ofFn fun i => codeNat (p i)++codeNat (rel i)++
      listCode (fun z : ℕ × ℚ => codeNat z.1++ratBits z.2) (F i)).flatten →
    ∃ S, generalSchedule p rel S ∧
      r.output=listCode (fun z : Interval n => codeNat z.1.val++codeNat z.2.1++codeNat z.2.2) S ∧
      ∀ T, generalSchedule p rel T → ((scheduleCost F S:ℚ):ℝ) ≤ K*((scheduleCost F T:ℚ):ℝ))

/-- The kth vector is visible only after k earlier full output blocks. Addressed input reads
and emission each cost one word instruction. User code, working memory and random tape persist. -/
inductive StreamWord where | basic (i : WordRAM.Instr) | input (dst ptr : ℕ)
def omvRun {n w} (p : List StreamWord) (M : Fin n → Cube n) (V : Fin n → Cube n) :
    (t : ℕ) → (Fin t → Fin (2^w)) → WordRAM.State w → Option (List (BitVec w))
  | 0,_,_ => none
  | t+1,r,s =>
    let again := omvRun p M V t (fun i => r i.succ)
    match p[s.pc]? with
    | none => none
    | some (.basic _) =>
        let raw := p.map (fun op => match op with | .basic a => a | _ => WordRAM.Instr.jump 0)
        match WordRAM.step raw s with
        | .halt _ => some s.outRev.reverse
        | .go u => again u
        | .draw f => again (f (BitVec.ofNat w (r 0).val))
    | some (.input dst ptr) =>
        let available := ((List.ofFn fun i => WordRAM.words w (V i)).take (s.outRev.length/n+1)).flatten
        again {s with pc:=s.pc+1, reg:=Function.update s.reg dst (BitVec.ofInt w (available.getD (s.reg ptr).toNat 0))}
def TCS6503 : Prop := by
  classical exact ∃ (p : List StreamWord) (ε : ℝ) (B C : ℕ), 0 < ε ∧ ε < 1 ∧ 3 ≤ B ∧
    ∀ n ≥ 2, ∀ M V : Fin n → Cube n, let w := B*WordRAM.clog (n+2); let t := (C+1)*WordRAM.funds n (3-ε)
    let x : List ℤ := (n:ℤ)::(List.ofFn fun i => WordRAM.words w (M i)).flatten
    let run := fun r => omvRun p M V t r (WordRAM.start w x)
    let ans := (List.ofFn fun j => List.ofFn fun i => (decide (∃ k, M i k=true ∧ V j k=true)).toNat).flatten
    (∀ r, (run r).isSome) ∧ 2*Fintype.card (Fin t → Fin (2^w)) ≤ 3*(Finset.univ.filter
      (fun r => ∃ y, run r=some y ∧ y.map BitVec.toNat=ans)).card
end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Streams.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section
/-! Machine with register-indirect addressing and unbounded natural registers.
The finite execution trace records both bit-cost clocks and all emitted bits. -/
inductive RegOp where
  | set (i a : ℕ) | load (i ptr : ℕ) | store (ptr j : ℕ)
  | add (i j k : ℕ) | sub (i j k : ℕ) | mul (i j k : ℕ)
  | branch (j k dst : ℕ) | jump (dst : ℕ) | emit (j : ℕ) | halt
structure RegState where
  pc : ℕ
  r : ℕ → ℕ
  used : Finset ℕ
  clock : ℕ
  out : Bits
  stopped : Bool
def rbits (a : ℕ) := a.log2+1
def RegState.space (s : RegState) := ∑ i ∈ s.used, (rbits i+rbits (s.r i))
def regStart (x : Bits) : RegState :=
  ⟨0,fun i => if i=0 then x.length else (x[i-1]?.getD false).toNat, Finset.range (x.length+1),0,[],false⟩
def regStep (P : List RegOp) (unitIndex : Bool) (s : RegState) : RegState := Id.run do
  if s.stopped then return s
  let next := {s with pc:=s.pc+1,clock:=s.clock+1}
  let write (i v cost : ℕ) := {next with r:=Function.update s.r i v, used:=(if v=0 then s.used.erase i else insert i s.used), clock:=next.clock+cost}
  let addr (i : ℕ) := if unitIndex then 0 else rbits i + rbits (s.r i)
  match P[s.pc]? with
  | none => return next
  | some .halt => return {next with stopped:=true}
  | some (.jump q) => return {next with pc:=q}
  | some (.branch j k q) => return {next with pc:=(if s.r j ≤ s.r k then q else next.pc), clock:=next.clock+rbits (s.r j)+rbits (s.r k)}
  | some (.emit j) => return {next with out:=s.out++[decide (s.r j ≠ 0)]}
  | some (.set i v) => return write i v (rbits v)
  | some (.load i j) => return write i (s.r (s.r j)) (addr (s.r j))
  | some (.store j k) => return write (s.r j) (s.r k) (addr (s.r j))
  | some (.add i j k) => return write i (s.r j+s.r k) (rbits (s.r j)+rbits (s.r k))
  | some (.sub i j k) => return write i (s.r j-s.r k) (rbits (s.r j)+rbits (s.r k))
  | some (.mul i j k) => return write i (s.r j*s.r k) (if unitIndex then rbits (s.r j)+rbits (s.r k) else rbits (s.r j)*rbits (s.r k))
def regRun (P : List RegOp) (unitIndex : Bool) (x : Bits) (t : ℕ) := (regStep P unitIndex)^[t] (regStart x)
/-! Bit-cost RAM. A local instruction's arithmetic or string operation is an
actual finite deterministic multitape program on explicitly framed operands.
Its transition count, input reads, and produced bits are charged. Random-access
instructions charge the pointer and the datum that crosses the memory interface.
No fixed schoolbook implementation is imposed on multiplication or division. -/
inductive BitInstr where
  | lit (dst : ℕ) (value : Bits)
  | localOp (dst : ℕ) (src : List ℕ) (algorithm : TM)
  | load (dst ptr : ℕ) | store (ptr src : ℕ)
  | branch (src ifEmpty ifNonempty : ℕ)
  | output (src : ℕ) | halt
structure BitState where
  pc : ℕ
  regs : ℕ → Bits
  mem : ℕ → Bits
  printed : Bits
  time : ℕ

def address (x : Bits) := x.foldl (fun a b => 2*a+b.toNat) 0
def bitStart (x : Bits) : BitState := ⟨0,fun i => if i=0 then x else [],fun _ => [],[],0⟩
def bitStep (P : List BitInstr) (s z : BitState) : Prop :=
  let next (cost : ℕ) := {s with pc:=s.pc+1,time:=s.time+1+cost}
  let written (i : ℕ) (w : Bits) (cost : ℕ) :=
    {(next (cost+w.length)) with regs:=Function.update s.regs i w}
  match P[s.pc]? with
  | none | some .halt => False
  | some (.lit i w) => z=written i w 0
  | some (.localOp i js M) =>
    let x := tuple (js.map s.regs)
    ∃ fuel r, Deterministic M ∧ execD M x fuel=some r ∧ z=written i r.output (x.length+fuel)
  | some (.load i j) =>
    let a := s.regs j; let w := s.mem (address a)
    z=written i w (a.length+w.length)
  | some (.store j k) =>
    let a := s.regs j; let w := s.regs k
    z={(next (a.length+2*w.length)) with mem:=Function.update s.mem (address a) w}
  | some (.branch j l r) => z={(next (s.regs j).length) with pc:=if (s.regs j).isEmpty then l else r}
  | some (.output j) => z={(next (2*(s.regs j).length)) with printed:=s.printed++s.regs j}

def TCS0805 : Prop := by
  classical exact ∃ (P : List BitInstr) (K c : ℝ) (N : ℕ), 0 < K ∧ 1 < c ∧ c < 2 ∧
    ∀ n (R : Fin n → Fin n → Bool), (∀ i, R i i=true) → (∀ i j, R i j=true → R j i=true → i=j) →
    (∀ i j k, R i j=true → R j k=true → R i k=true) →
    let x := codeNat n++table (fun b => [b]) R
    let count := (Finset.univ.filter (fun p : Equiv.Perm (Fin n) => ∀ i j, R i j=true → p i ≤ p j)).card
    ∃ s, Relation.ReflTransGen (bitStep P) (bitStart x) s ∧ P[s.pc]?=some .halt ∧
         s.printed=bin count ∧ (N ≤ n → ((s.time+1:ℕ):ℝ) ≤ K*c^n)

def TCS7086 : Prop := ∃ (P : List RegOp) (C a b d : ℕ), ∀ n m (M : Fin n → Fin m → Bool),
  let zeroSum (S : Subsets m) := S.Nonempty ∧ ∀ i, (S.filter (fun j => M i j)).card % 2 = 0
  let x := unary n++unary m++table (fun b => [b]) M
  ∃ (L : List (Subsets m)) (t : ℕ), enumeration (minimal zeroSum) L ∧
  (∀ j ≤ t, (regRun P true x j).space ≤ (C+1)*(x.length+1)^d) ∧
  (let s := regRun P true x t; s.stopped=true ∧ s.out=L.flatMap setBits ∧
     s.clock ≤ (C+1)*(x.length+1)^b*(L.length+1)^a) ∧
  ∀ j, j ≤ L.length → ∃ u ≤ t, let s := regRun P true x u
    ((L.take j).flatMap setBits).IsPrefix s.out ∧ s.clock ≤ (C+1)*(x.length+1)^b*(j+1)^a

structure DigitMachine (b : ℕ) where
  q : ℕ
  alphabet : ℕ
  tapes : ℕ
  step : Fin (q+1) → (Fin tapes → Fin (alphabet+1)) →
    Fin (q+1) × (Fin tapes → Fin (alphabet+1)) × (Fin tapes → Motion) × Option (Fin b)
structure DState {b} (M : DigitMachine b) where
  q : Fin (M.q+1)
  h : Fin M.tapes → ℤ
  mem : Fin M.tapes → ℤ → Fin (M.alphabet+1)
  out : List (Fin b)
def dStep {b} (M : DigitMachine b) (s : DState M) : DState M :=
  let a := M.step s.q (fun i => s.mem i (s.h i))
  ⟨a.1,fun i => shift (s.h i) (a.2.2.1 i),fun i => Function.update (s.mem i) (s.h i) (a.2.1 i),
    s.out ++ a.2.2.2.toList⟩
def TCS7159 : Prop := ∀ b : ℕ, 2 ≤ b → ∀ (x : ℝ) (dig : ℕ → Fin b), 0 ≤ x → x < 1 →
  x = ∑' i : ℕ, (dig i).val / (b:ℝ)^(i+1) → (∀ N, ∃ i ≥ N, (dig i).val+1 < b) →
  (∃ (M : DigitMachine b) (C : ℕ) (t : ℕ → ℕ), t 0=0 ∧ ∀ i,
    t i < t (i+1) ∧ t (i+1) ≤ t i+C ∧
    (((dStep M)^[t (i+1)]) ⟨0,fun _ => 0,fun _ _ => 0,[]⟩).out = List.ofFn (fun j : Fin (i+1) => dig j.val)) →
  (∃ q : ℚ, (q:ℝ)=x) ∨ ¬∃ a : List ℤ, (∃ c ∈ a, c≠0) ∧
    (∑ i : Fin a.length, (a[i.val]:ℝ)*x^i.val)=0
end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/UnboundedReal.lean -/
section
namespace Atlas500.GroupC.UnboundedReal
open Atlas500.B.Extended AtlasA MeasureTheory ProbabilityTheory
noncomputable section
open Classical

def fieldProgram (P : List Atlas500.B.Extended.Op) := rational P ∧ onlyBits P ∧ ∀ i j, Atlas500.B.Extended.Op.base (.sqrt i j)∉P

/-- A real array is accessible by integer address. The integer address registers
are unbounded naturals; the finite program has no access to digits of real cells. -/
def unboundedChance (P : List Atlas500.B.Extended.Op) (n : Nat) (z : List ℝ) (t : Nat) (ok : List Nat → Prop) : ℝ :=
  let input := Cell.idx n :: z.map Cell.real
  avg (fun r : Cube t => if ∃ o, ok o ∧
    eRun P input (fun _ _ => true) (finiteTape r false) (fun _ => 0) t 0 {} =
      some (o.map Cell.idx) then 1 else 0)

def randomAssignment : Prop := ∃ (p : List Atlas500.B.Extended.Op) (a b : ℕ) (η : ℕ → ℝ),
  fieldProgram p ∧ (∀ n, 0 ≤ η n) ∧ (∀ ζ : ℝ, 0 < ζ → ∃ N, ∀ n ≥ N, η n < ζ) ∧
  let experiment (n t : ℕ) (z : (Fin n × Fin n × Fin n) → ℝ) (ok : List ℕ → Prop) :=
    unboundedChance p n ((List.ofFn fun i => (List.ofFn fun j =>
      (List.ofFn fun k => z (i,j,k))).flatten).flatten) t ok
  (∀ n ≥ 1, ∀ z, (∀ e, 0 ≤ z e) → experiment n (poly a b n) z (fun o =>
    ∃ u v : Equiv.Perm (Fin n), o=permList u++permList v) = 1) ∧
  ∀ ζ : ℝ, 0 < ζ → ∃ N, ∀ n ≥ max N 1, (1-ζ) ≤ ∫ z,
    experiment n (poly a b n) z (fun o => ∃ u v : Equiv.Perm (Fin n), o=permList u++permList v ∧
      ∀ h j : Equiv.Perm (Fin n), (∑ i, z (i,u i,v i)) ≤ (1+η n)*(∑ i, z (i,h i,j i)))
    ∂independentLaw (volume.withDensity (fun x => if 0 ≤ x then ENNReal.ofReal (Real.exp (-x)) else 0))

def randomTSP : Prop := ∃ (p : List Atlas500.B.Extended.Op) (a b : ℕ), fieldProgram p ∧
  ∀ (n : ℕ) (hn : 2 ≤ n),
  let good (d : (Fin n × Fin n) → ℝ) (o : List ℕ) := ∃ u : Equiv.Perm (Fin n), o=permList u ∧
    ∀ v, tourCost (by omega : 0<n) (fun i j => d (i,j)) u ≤ tourCost (by omega : 0<n) (fun i j => d (i,j)) v
  let sample (d : (Fin n × Fin n) → ℝ) (t : ℕ) (ok : List ℕ → Prop) :=
    unboundedChance p n ((List.ofFn fun i =>
      (List.ofFn fun j => if i=j then 0 else d (i,j))).flatten) t ok
  (∀ (d : (Fin n × Fin n) → ℝ) (t : ℕ) (r : Cube t) (out : List Cell),
    let input := Cell.idx n :: ((List.ofFn fun i =>
      (List.ofFn fun j => if i=j then 0 else d (i,j))).flatten).map Cell.real
    eRun p input (fun _ _ => true) (finiteTape r false) (fun _ => 0) t 0 {} = some out →
      ∃ o, out = o.map Cell.idx ∧ good d o) ∧
  (∀ ζ : ℝ, 0 < ζ → ∃ t, 1-ζ ≤ ∫ d, sample d t (good d) ∂independentLaw unitLaw) ∧
  (∀ ζ : ℝ, 0 < ζ → ∃ N : ℕ, ∀ m ≥ max 2 N, 1-ζ ≤
   ∫ d : (Fin m × Fin m) → ℝ, unboundedChance p m
      ((List.ofFn fun i => (List.ofFn fun j => if i=j then 0 else d (i,j))).flatten) (poly a b m)
      (fun _ => True) ∂independentLaw unitLaw)

end
end Atlas500.GroupC.UnboundedReal
end


/-- The TCS-7159 predicate from this collection of definitions. -/
noncomputable def TCS500_C_Algorithms := @Atlas500.GroupC.TCS7159


