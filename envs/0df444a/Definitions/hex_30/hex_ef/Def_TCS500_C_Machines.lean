-- Prove2me | Definitions.hex_30.hex_ef.Def_TCS500_C_Machines
-- name    : TCS500_C_Machines
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:27.110587+00:00
-- url     : https://prove2.me/theorems/30ef2d92-545f-5ab2-81fb-755a456e9ff7
-- title:
--   TCS500 · Finite graphs, abstract machines and uniform generators
-- statement:
--   Defines graph and cube parameters, resource-bounded uniform machines, algorithm predicates, and the evaluation of generator programs.
--
--   These definitions specify the models and predicates for the following TCS500 questions: TCS-0003, TCS-0026, TCS-1004, TCS-1005, TCS-2783, TCS-5892, TCS-6105, TCS-6511, TCS-6581, TCS-6587, TCS-6590, TCS-6592, TCS-6603, TCS-6604, TCS-6605, TCS-6628, TCS-6629, TCS-6652, TCS-6653, TCS-6664, TCS-6699, TCS-6728, TCS-6820, TCS-6821, TCS-6974, TCS-7035, TCS-7112, TCS-7162, TCS-7193, TCS-7216, TCS-7218, TCS-7219, TCS-7222, TCS-7240, TCS-7248, TCS-7251, TCS-7266, TCS-7282, TCS-7289, TCS-7356, TCS-7488.
-- source:
--   Václav Rozhoň, TCS500 Atlas, reviewed Lean edition 59bcdc22affdca1f5b84162a707ff9948f276023. https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Graphs.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Cube.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Machines.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Algorithms.lean https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/GeneratorMachine.lean

import Definitions.hex_59.hex_d0.Def_TCS500_A_Foundations
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Coloring.VertexColoring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

/- TCS500 formalization by Václav Rozhoň. Source edition 59bcdc22affdca1f5b84162a707ff9948f276023. -/
set_option autoImplicit true

/- Source: Atlas500/GroupC/Graphs.lean -/
section
namespace Atlas500.GroupC
open SimpleGraph

abbrev Graph (n : Nat) := SimpleGraph (Fin n)

def cyclic {n : Nat} (R : Fin n → Fin n → Prop) (l : Nat) : Prop :=
  ∃ (pos : 0 < l) (p : Fin l ↪ Fin n),
    ∀ i : Fin l, R (p i) (p ⟨(i.val + 1) % l, Nat.mod_lt _ pos⟩)

def tree {n : Nat} (G : Graph n) : Prop :=
  G.Connected ∧ ∀ l, 3 ≤ l → ¬ cyclic G.Adj l

/-- A set of vertices is mapped injectively, preserving both edges and nonedges. -/
def inducedCopy {n h : Nat} (H : Graph h) (G : Graph n) : Prop :=
  ∃ f : Fin h ↪ Fin n, ∀ u v, H.Adj u v ↔ G.Adj (f u) (f v)

def TCS6652 : Prop :=
  ∀ h, 2 ≤ h → ∀ H : Graph h, ∃ c : ℝ, 0 < c ∧
    ∀ n, 1 ≤ n → ∀ G : Graph n, ¬ inducedCopy H G →
      (n : ℝ) ^ c ≤ (max G.cliqueNum G.indepNum : ℕ)

structure Multi (n m : Nat) where
  left : Fin m → Fin n
  right : Fin m → Fin n
  loopless : ∀ e, left e ≠ right e

def Multi.bridgeless {n m} (G : Multi n m) : Prop :=
  ∀ e : Fin m, Relation.ReflTransGen (fun u v =>
    ∃ f : Fin m, f ≠ e ∧ (G.left f = u ∧ G.right f = v ∨ G.left f = v ∧ G.right f = u))
    (G.left e) (G.right e)

def TCS7248 : Prop :=
  ∀ n m (G : Multi n m), G.bridgeless →
    ∃ z : Fin m → ℤ, (∀ e, 1 ≤ (z e).natAbs ∧ (z e).natAbs ≤ 4) ∧
      ∀ u, (∑ e, if G.left e = u then z e else 0) =
        ∑ e, if G.right e = u then z e else 0

noncomputable def TCS2783 : Prop := by
  classical
  exact ∀ k : ℕ, 1 ≤ k → ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ n ≥ N,
    ∃ G : Graph n, c * (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (G.edgeFinset.card : ℝ) ∧
      ∀ l, 3 ≤ l → l < 2*k+2 → ¬ cyclic G.Adj l

def TCS6653 : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ T : Graph h, tree T → ∀ r : ℕ, 1 ≤ r →
    ∃ B : ℕ, ∀ n (G : Graph n), G.cliqueNum ≤ r → ¬ inducedCopy T G → G.Colorable B

def TCS7216 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G H : Graph n,
    (∃ p : Equiv.Perm (Fin n), ∀ v, Nonempty
      ((G.induce {w | w ≠ v}) ≃g (H.induce {w | w ≠ p v}))) → Nonempty (G ≃g H)

def Multi.proper {n m} {Color : Type} (G : Multi n m) (c : Fin m → Color) : Prop :=
  ∀ e f, e ≠ f → (G.left e = G.left f ∨ G.left e = G.right f ∨
    G.right e = G.left f ∨ G.right e = G.right f) → c e ≠ c f

/-- Any feasible palette size k may be used; taking the least gives the card. -/
def TCS7218 : Prop :=
  ∀ n m (G : Multi n m) (k : ℕ), (∃ c : Fin m → Fin k, G.proper c) →
    ∀ L : Fin m → Finset ℕ, (∀ e, k ≤ (L e).card) →
      ∃ c : Fin m → ℕ, G.proper c ∧ ∀ e, c e ∈ L e

noncomputable def TCS7251 : Prop := by
  classical
  exact ∀ n r : ℕ, 2 ≤ n → 1 ≤ r → r < n → ∀ R : Fin n → Fin n → Prop,
    (∀ v, ¬ R v v) → (∀ v, r ≤ (Finset.univ.filter (R v)).card) →
    ∃ l, 2 ≤ l ∧ l ≤ (n+r-1)/r ∧ cyclic R l

def TCS7289 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ G : Graph n, G.Connected →
    (∀ u v : Fin n, ∃ f : G ≃g G, f u = v) →
    ∃ p : Equiv.Perm (Fin n), ∀ i (hi : i+1 < n),
      G.Adj (p ⟨i, Nat.lt_of_succ_lt hi⟩) (p ⟨i+1, hi⟩)

abbrev Arc (n : Nat) := Fin n × Fin n

def arborescence {n} (A : Finset (Arc n)) (r : Fin n) (T : Finset (Arc n)) : Prop :=
  T ⊆ A ∧ T.card = n-1 ∧ (∀ v, (T.filter (fun e => e.2 = v)).card = if v = r then 0 else 1) ∧
  ∀ v, Relation.ReflTransGen (fun u w => (u,w) ∈ T) r v

def TCS7488 : Prop :=
  ∀ n (A : Finset (Arc n)) (r : Fin n), (∀ e ∈ A, e.1 ≠ e.2) →
    (∃ T, arborescence A r T) → ∃ L : List (Finset (Arc n)), L.Nodup ∧
      (∀ T, T ∈ L ↔ arborescence A r T) ∧ L.IsChain (fun X Y => (X \ Y).card = 1 ∧ (Y \ X).card = 1)

end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Cube.lean -/
section
namespace Atlas500.GroupC
noncomputable section
open Finset

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Subsets (n : ℕ) := Finset (Fin n)

def sign (b : Bool) : ℝ := if b then 1 else -1
def log₂ (x : ℝ) : ℝ := Real.log x / Real.log 2
def avg {n : ℕ} (f : Cube n → ℝ) : ℝ := (∑ x, f x) / 2^n
def character {n : ℕ} (s : Subsets n) (x : Cube n) : ℝ := ∏ i ∈ s, sign (x i)
def fourier {n : ℕ} (f : Cube n → Bool) (s : Subsets n) :=
  avg (fun x => sign (f x) * character s x)
def energy {n : ℕ} (f : Cube n → Bool) (s : Subsets n) := (fourier f s)^2
def infSum {n : ℕ} (f : Cube n → Bool) : ℝ := ∑ s : Subsets n, s.card * energy f s

def TCS6604 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n, 1 ≤ n → ∀ f : Cube n → Bool,
    (∑ s : Subsets n, energy f s * log₂ (1 / energy f s)) ≤ C * infSum f

abbrev DNF (n : ℕ) := List (List (Fin n × Bool))
def dnfEval {n} (F : DNF n) (x : Cube n) := F.any (fun t => t.all (fun l => x l.1 == l.2))

def TCS6581 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n s : ℕ, 1 ≤ n → 2 ≤ s → ∀ F : DNF n, F.length ≤ s →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ K : Finset (Subsets n),
      K.card ≤ ⌈(s : ℝ) ^ (C * log₂ (1/ε))⌉₊ ∧
        (∑ S ∈ (Finset.univ \ K), energy (dnfEval F) S) ≤ ε

def polynomial {n} (a : Subsets n → ℝ) (x : Cube n) : ℝ := ∑ s, a s * character s x
def degreeAtMost {n} (a : Subsets n → ℝ) (d : ℕ) := ∀ s, d < s.card → a s = 0

def TCS6605 : Prop := ∃ C : ℕ, 0 < C ∧ ∀ n d, 1 ≤ d → d ≤ n →
  ∀ a : Subsets n → ℝ, degreeAtMost a d → (∀ x, 0 ≤ polynomial a x ∧ polynomial a x ≤ 1) →
  ∃ i : Fin n, ((∑ s ∈ Finset.univ.filter (fun s : Subsets n => s.Nonempty), (a s)^2) / d)^C
    ≤ ∑ s ∈ Finset.univ.filter (fun s : Subsets n => i ∈ s), (a s)^2

def TCS6664 : Prop := by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ n d, 1 ≤ d → d ≤ n → ∀ a : Subsets n → ℝ,
    degreeAtMost a d → (∀ x, polynomial a x ≠ 0) →
    infSum (fun x => decide (0 < polynomial a x)) ≤ C*d*Real.sqrt n

inductive Query (X : Type) where
  | leaf (b : Bool)
  | ask (e : X) (no yes : Query X)

def Query.run {X : Type} (x : X → Bool) : Query X → Nat × Bool
  | .leaf b => (0,b)
  | .ask e no yes => let v := if x e then yes.run x else no.run x; (v.1+1,v.2)

def TCS7219 : Prop := by
  classical
  exact ∀ n : ℕ, 2 ≤ n → ∀ f : Graph n → Bool,
    (∀ G H, Nonempty (G ≃g H) → f G = f H) → (∀ G H, G ≤ H → f G = true → f H = true) →
    (∃ G H, f G ≠ f H) → ∀ t : Query (Fin n × Fin n),
    (∀ G, (t.run (fun e => decide (G.Adj e.1 e.2))).2 = f G) →
    ∃ G : Graph n, n*(n-1)/2 ≤ (t.run (fun e => decide (G.Adj e.1 e.2))).1

inductive Protocol (X Y Z : Type) where
  | stop (output : Z)
  | alice (send : X → Bool) (no yes : Protocol X Y Z)
  | bob (send : Y → Bool) (no yes : Protocol X Y Z)

def Protocol.run {X Y Z : Type} (x : X) (y : Y) : Protocol X Y Z → ℕ × Z
  | .stop out => (0,out)
  | .alice send no yes => let a := if send x then yes.run x y else no.run x y; (a.1+1,a.2)
  | .bob send no yes => let a := if send y then yes.run x y else no.run x y; (a.1+1,a.2)

/-- Ordinary real rank via the least inner dimension of a real matrix factorization. -/
def rank01 {p q} (f : Fin p → Fin q → Bool) := sInf {r : ℕ |
  ∃ (u : Fin p → Fin r → ℝ) (v : Fin r → Fin q → ℝ),
  ∀ x y, (if f x y then (1:ℝ) else 0) = ∑ j, u x j * v j y}

def TCS6603 : Prop := ∃ C k : ℕ, 1 ≤ C ∧ 1 ≤ k ∧ ∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
  ∀ f : Fin p → Fin q → Bool, ∃ t : Protocol (Fin p) (Fin q) Bool, ∀ x y,
    (t.run x y).2 = f x y ∧ ((t.run x y).1 : ℝ) ≤ C * (log₂ (rank01 f + 2))^k

def randomizedCost {X Y Z : Type} (f : X → Y → Z) := sInf {cost : ℕ |
  ∃ (r : ℕ) (t : Cube r → Protocol X Y (Y → Z)), ∀ x y,
    (∀ a, ((t a).run x y).1 ≤ cost) ∧
    avg (fun a => by classical exact if ((t a).run x y).2 y = f x y then 1 else 0) ≥ 2/3}

def TCS5892 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p q k : ℕ, 0 < p → 0 < q → 0 < k → ∀ f : Fin p → Fin q → Bool,
    c*k*randomizedCost f ≤ (randomizedCost
      (fun (x : Fin k → Fin p) (y : Fin k → Fin q) (i : Fin k) => f (x i) (y i)) : ℝ)

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Machines.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section

def unary (n : ℕ) : Bits := List.replicate n true ++ [false]
def intBits (z : ℤ) : Bits := decide (z < 0) :: codeNat z.natAbs
def ratBits (z : ℚ) : Bits := intBits z.num ++ codeNat z.den
def listCode {A : Type} (enc : A → Bits) (xs : List A) := codeNat xs.length ++ xs.flatMap enc
def table {n m : ℕ} {A : Type} (enc : A → Bits) (t : Fin n → Fin m → A) : Bits :=
  (List.ofFn fun i => (List.ofFn fun j => enc (t i j)).flatten).flatten
def graphBits {n} (G : Graph n) : Bits := by
  classical exact unary n ++ table (fun b => [b]) (fun i j => decide (G.Adj i j))
def setBits {n : ℕ} (S : Finset (Fin n)) : Bits := List.ofFn fun i => decide (i ∈ S)
def oracle {t} (r : Cube t) (i : ℕ) := if h : i < t then r ⟨i,h⟩ else false
def execD (M : TM) (x : Bits) (t : ℕ) := M.exec x (fun _ => false) t (initial M)
def execR (M : TM) (x : Bits) {t : ℕ} (r : Cube t) := M.exec x (oracle r) t (initial M)
def outcome (M : TM) (x : Bits) (t : ℕ) (cond : Result → Prop) :=
  ∃ a, execD M x t = some a ∧ cond a
def everyRun (M : TM) (x : Bits) (t : ℕ) (cond : Result → Prop) :=
  ∀ r : Cube t, ∃ a, execR M x r = some a ∧ cond a
def chance (M : TM) (x : Bits) (t : ℕ) (cond : Result → Prop) : ℝ := by
  classical exact avg (fun r : Cube t => if ∃ a, execR M x r = some a ∧ cond a then 1 else 0)
def correct (P : Prop) (r : Result) := (r.yes = true ↔ P)
def detPoly (test : Bits → Result → Prop) : Prop :=
  ∃ (M : TM) (c d : ℕ), Deterministic M ∧ ∀ x, outcome M x (poly c d x.length) (test x)
def randomized (sp : Option (ℕ → ℕ)) (L : Lang) : Prop :=
  ∃ (M : TM) (a b : ℕ), ∀ x,
    let t := poly a b x.length
    everyRun M x t (fun r => within sp x.length r.work) ∧ 2/3 ≤ chance M x t (correct (L x))
def BPP (L : Lang) := randomized none L
def TCS0003 : Prop := ∀ L, BPP L → P L
def TCS0026 : Prop := ∀ L, (∃ c : ℕ, randomized (some fun n => (c+1)*logSize n) L) → LogClass true L
def TCS1005 : Prop := ∀ L, BPP L → ∀ k : ℕ, 0 < k → ∃ c : ℕ,
  Class true (some fun n => (c+1)*⌈(2:ℝ)^((n:ℝ)^(1/(k:ℝ)))⌉₊) none L

def messageLength (p : ℕ → ℕ) : Prop :=
  (∃ c d, ∀ n, p n ≤ poly c d n) ∧
  ∃ f, FP f ∧ ∀ n, f (List.replicate n true) = bin (p n)

def AM (L : Lang) : Prop := by
  classical
  exact ∃ (V : Lang) (p q : ℕ → ℕ), P V ∧ messageLength p ∧ messageLength q ∧ ∀ x,
    let prob := avg (fun r : Cube (p x.length) =>
      if ∃ y : Cube (q x.length), V (tuple [x,List.ofFn r,List.ofFn y]) then 1 else 0)
    (L x → 2/3 ≤ prob) ∧ (¬ L x → prob ≤ 1/3)
def TCS6699 : Prop := ∀ L, AM L → ∃ (W : Lang) (s : ℕ → ℕ),
  P W ∧ messageLength s ∧ ∀ x, L x ↔ ∃ z : Cube (s x.length), W (pair x (List.ofFn z))

def countWitnesses (V : Lang) (w : ℕ) (x : Bits) : ℕ := by
  classical exact (Finset.univ.filter (fun a : Cube w => V (pair x (List.ofFn a)))).card
def sharpP (f : Bits → ℕ) := ∃ (V : Lang) (a b : ℕ), P V ∧
  ∀ x, f x = countWitnesses V (poly a b x.length) x
def TCS6820 : Prop := ∀ f, sharpP f → FP (fun x => bin (f x))
def TCS6821 : Prop := (∀ L, NP L → P L) → TCS6820

def TCS7222 : Prop := P (fun x => ∃ (n m : ℕ) (G : Graph n) (H : Graph m),
  x = graphBits G ++ graphBits H ∧ Nonempty (G ≃g H))

def TCS6592 : Prop := ∃ (M : TM) (f : ℕ → ℕ) (c : ℕ) (g : Bits → Bits),
  Deterministic M ∧ Computed g ∧ (∀ k, 0 < f k ∧ g (bin k) = bin (f k)) ∧
  (∃ a b : ℕ, ∀ x : Bits, (¬∃ (n : ℕ) (G : Graph n) (k : ℕ), x = graphBits G ++ bin k) →
    outcome M x (poly a b x.length) (fun r => r.yes = false)) ∧
  ∀ n (G : Graph n) (k : ℕ), let x := graphBits G ++ bin k
  outcome M x (f k * (x.length+2)^c) (correct (∃ S : Finset (Fin n), S.card = k ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v))

/-- Fixed-width big-endian and the Atlas SAT length-prefixed integer convention. -/
def fixedBits (width value : ℕ) : Bits := (List.range width).reverse.map value.testBit
def satNat (k : ℕ) : Bits := codeNat (k+1)

def TCS7035 : Prop := ∃ (M : TM) (A c d : ℕ), Deterministic M ∧
  ∀ n (R : Fin n → Fin n → Bool) (k : ℕ), 1 ≤ n → k ≤ n →
  let x := unary n ++ table (fun b => [b]) R ++ fixedBits (n.log2+1) k
  outcome M x ((A+1)*2^((c+1)*k)*(n+1)^d) (correct (∃ S : Finset (Fin n), S.card ≤ k ∧
    ∀ l, 1 ≤ l → ¬ cyclic (fun u v => R u v = true ∧ u ∉ S ∧ v ∉ S) l))

def triangleBits {n} (G : Graph n) : Bits := by
  classical exact unary n ++ (List.finRange n).flatMap (fun i =>
    ((List.finRange n).filter (fun j => i < j)).map (fun j => decide (G.Adj i j)))

def rejectsMalformed (M : TM) (valid : Bits → Prop) : Prop :=
  ∃ a b : ℕ, ∀ x, ¬ valid x → outcome M x (poly a b x.length) (fun r => r.yes = false)

def TCS6728 : Prop := ∃ (M : TM) (K c d : ℕ), Deterministic M ∧
  rejectsMalformed M (fun x => ∃ (n : ℕ) (G : Graph n), x = triangleBits G) ∧
  ∀ n (G : Graph n), outcome M (triangleBits G) ((K+1)*2^n*(n+1)^c)
    (fun r => r.output = bin (sInf {q : ℕ | G.Colorable q}) ∧ r.work ≤ (K+1)*(n+1)^d)

inductive Formula where
  | var (i : ℕ)
  | neg (a : Formula)
  | conj (a b : Formula)
  | disj (a b : Formula)

def Formula.enc : Formula → Bits
  | .var i => [false,false] ++ codeNat i
  | .neg a => [false,true] ++ a.enc
  | .conj a b => [true,false] ++ a.enc ++ b.enc
  | .disj a b => [true,true] ++ a.enc ++ b.enc

def Formula.eval (v : ℕ → Bool) : Formula → Bool
  | .var i => v i
  | .neg a => !(a.eval v)
  | .conj a b => a.eval v && b.eval v
  | .disj a b => a.eval v || b.eval v
def Formula.vars : Formula → Finset ℕ
  | .var i => {i}
  | .neg a => a.vars
  | .conj a b | .disj a b => a.vars ∪ b.vars

def proofSystem (f : Bits → Bits) := FP f ∧ ∀ w,
  (∃ x, f x = w) ↔ ∃ p : Formula, p.enc = w ∧ ∀ v, p.eval v = true
def TCS7162 : Prop := ∃ f, proofSystem f ∧ ∀ g, proofSystem g →
  ∃ h, FP h ∧ ∀ x, f (h x) = g x
/-- Preorder SAT tree. Vertex zero in Fin n denotes the first named variable x₁. -/
inductive SatTree (n : ℕ) where
  | const (b : Bool) | var (i : Fin n) | neg (p : SatTree n)
  | conj (p q : SatTree n) | disj (p q : SatTree n)
def SatTree.bits {n} : SatTree n → Bits
  | .const b => [false,false,b]
  | .var i => [false,true,false] ++ satNat (i.val+1)
  | .neg p => [false,true,true] ++ p.bits
  | .conj p q => [true,false,false] ++ p.bits ++ q.bits
  | .disj p q => [true,false,true] ++ p.bits ++ q.bits
def SatTree.used {n} : SatTree n → Finset (Fin n)
  | .const _ => ∅ | .var i => {i} | .neg p => p.used
  | .conj p q | .disj p q => p.used ∪ q.used
def SatTree.truth {n} (x : Cube n) : SatTree n → Bool
  | .const b => b | .var i => x i | .neg p => !(p.truth x)
  | .conj p q => p.truth x && q.truth x | .disj p q => p.truth x || q.truth x

def TCS6974 : Prop := ∃ (M : TM) (ε : ℚ) (K d : ℕ), 0 < ε ∧ ε < 1 ∧ Deterministic M ∧
  rejectsMalformed M (fun s => ∃ (n : ℕ) (p : SatTree n), p.used=Finset.univ ∧ s=satNat n ++ p.bits) ∧
  ∀ n (p : SatTree n), p.used=Finset.univ → let s := satNat n ++ p.bits
  outcome M s ⌊(K+1 : ℝ)*2^((1-(ε:ℝ))*n)*(s.length+1)^(d+1)⌋₊
    (correct (∃ x : Cube n, p.truth x=true))

abbrev Mat2 := Fin 2 → Fin 2 → ℤ
def mul2 (A B : Mat2) (i j : Fin 2) := ∑ k, A i k * B k j
def TCS7193 : Prop := Recursive (fun x => ∃ A : List Mat2, x = listCode (table intBits) A ∧
  ∃ h ∈ A, ∃ t : List Mat2, (∀ B ∈ t, B ∈ A) ∧ t.foldl mul2 h = (fun _ _ => 0))

abbrev DyadicPt := (ℤ × ℕ) × (ℤ × ℕ)
def point (v : DyadicPt) : ℝ × ℝ := (v.1.1 / (2:ℝ)^v.1.2,v.2.1 / (2:ℝ)^v.2.2)
def ptBits (v : DyadicPt) := intBits v.1.1 ++ codeNat v.1.2 ++ intBits v.2.1 ++ codeNat v.2.2
def orbit (c : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | n+1 => let z := orbit c n; (z.1^2-z.2^2+c.1,2*z.1*z.2+c.2)
def mandel (c : ℝ × ℝ) := ∀ n, (orbit c n).1^2 + (orbit c n).2^2 ≤ 4
def near (a b : ℝ × ℝ) (k : ℕ) := (a.1-b.1)^2+(a.2-b.2)^2 ≤ (1/(2:ℝ)^k)^2
def TCS6105 : Prop := ∃ f, Computed f ∧ ∀ k, ∃ L : List DyadicPt, L ≠ [] ∧
  f (bin k) = listCode ptBits L ∧ (∀ v ∈ L, ∃ c, mandel c ∧ near (point v) c k) ∧
  ∀ c, mandel c → ∃ v ∈ L, near c (point v) k

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/Algorithms.lean -/
section
namespace Atlas500.GroupC
open AtlasA
noncomputable section
open Finset

def triples {n} (F : DNF n) := unary n ++ listCode (listCode (fun l : Fin n × Bool =>
  codeNat l.1.val ++ [l.2])) F
def sizeSet {n} (G : Graph n) (S : Subsets n) : ℕ := by
  classical exact (Finset.univ.filter (fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ G.Adj e.1 e.2)).card
def crossing {n} (G : Graph n) (S : Subsets n) : ℕ := by
  classical exact (Finset.univ.filter (fun e : Fin n × Fin n =>
    e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2)).card
def validCut {n} (S : Subsets n) := 0 < S.card ∧ S.card < n
def sparsity {n} (G : Graph n) (S : Subsets n) : ℝ := (crossing G S : ℝ)/(S.card*(n-S.card):ℕ)

def TCS6587 : Prop := ∃ C : ℝ, 1 ≤ C ∧ detPoly (fun x r =>
  ∀ n (G : Graph n) (k : ℕ), 1 ≤ k → k ≤ n → x = graphBits G ++ codeNat k →
  ∃ S : Subsets n, r.output = setBits S ∧ S.card = k ∧
  ∀ T : Subsets n, T.card = k → sizeSet G T ≤ C*sizeSet G S)

def cover {n} (G : Graph n) (S : Subsets n) := ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S
def TCS7282 : Prop := ∃ ε : ℚ, 0 < ε ∧ ε < 1 ∧ detPoly (fun x r =>
  ∀ n (G : Graph n), x = graphBits G → ∃ S : Subsets n, r.output = setBits S ∧ cover G S ∧
    ∀ T : Subsets n, cover G T → (S.card : ℚ) ≤ (2-ε)*T.card)

def TCS7266 : Prop := ∃ (M : TM) (C : ℝ) (a b : ℕ), 1 ≤ C ∧ ∀ n, 2 ≤ n → ∀ G : Graph n,
  let x := graphBits G; let t := poly a b n
  everyRun M x t (fun r => ∃ S : Subsets n, validCut S ∧ r.output = setBits S) ∧
  2/3 ≤ chance M x t (fun r => ∃ S : Subsets n, validCut S ∧ r.output = setBits S ∧
    ∀ T : Subsets n, validCut T → sparsity G S ≤ C*sparsity G T)

def metricCost {n : ℕ} {K : Type} [Add K] [LE K] [Zero K] (d : Fin n → Fin n → K) :=
  (∀ i j, 0 ≤ d i j) ∧ (∀ i, d i i = 0) ∧ ∀ i j k, d i k ≤ d i j + d j k
def tourCost {n : ℕ} {K : Type} [AddCommMonoid K] (hn : 0 < n) (d : Fin n → Fin n → K)
    (p : Equiv.Perm (Fin n)) := ∑ i, d (p i) (p ⟨(i.val+1)%n,Nat.mod_lt _ hn⟩)
def tourBits {n} (p : Equiv.Perm (Fin n)) := (List.ofFn fun i => codeNat (p i).val).flatten
def TCS7356 : Prop := ∃ (M : TM) (a b : ℕ), ∀ n (hn : 0 < n) (d : Fin n → Fin n → ℚ),
  3 ≤ n → metricCost d → (∀ i j, i ≠ j → 0 < d i j) → (∀ i j, d i j = d j i) →
  let x := unary n ++ table ratBits d; let t := poly a b x.length
  ∃ p : Cube t → Equiv.Perm (Fin n),
    (∀ r, ∃ s, execR M x r = some s ∧ s.output = tourBits (p r)) ∧
    ∀ q, avg (fun r => ((tourCost hn d (p r) : ℚ) : ℝ)) ≤ 4/3*((tourCost hn d q : ℚ) : ℝ)

def lpFeasible {n} (x : Fin n → Fin n → ℝ) :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i, x i i = 0) ∧
  (∀ i, (∑ j, x i j) = 1 ∧ (∑ j, x j i) = 1) ∧
  ∀ S : Subsets n, validCut S → 1 ≤ ∑ i ∈ S, ∑ j ∈ Finset.univ \ S, x i j
def TCS6590 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ (hn : 0 < n) (d : Fin n → Fin n → ℝ),
  metricCost d → (∀ x, lpFeasible x → 0 < ∑ i, ∑ j, d i j * x i j) →
  ∀ x, lpFeasible x → ∃ p, tourCost hn d p ≤ 2*(∑ i, ∑ j, d i j*x i j)

def enumeration {A : Type} (P : A → Prop) (xs : List A) := xs.Nodup ∧ ∀ a, a ∈ xs ↔ P a
def transv {n} (H : List (Subsets n)) (S : Subsets n) := ∀ e ∈ H, ∃ i ∈ S, i ∈ e
def minimal {n} (P : Subsets n → Prop) (S : Subsets n) := P S ∧ ∀ T, T ⊂ S → ¬ P T
def setListBits {n} (S : Subsets n) := listCode (fun i : Fin n => codeNat i.val) (S.sort (· ≤ ·))
def TCS7112 : Prop := ∃ (M : TM) (a b : ℕ), Deterministic M ∧ ∀ n (H : List (Subsets n)),
  let x := unary n ++ listCode setListBits H
  ∃ L : List (Subsets n), enumeration (minimal (transv H)) L ∧
    let y := listCode setListBits L
    outcome M x (poly a b (x.length+y.length)) (fun r => r.output = y)

def approx (Z z ε : ℚ) := 0 ≤ z ∧ (1-ε)*Z ≤ z ∧ z ≤ (1+ε)*Z
def TCS1004 : Prop := ∃ (M : TM) (a b : ℕ), Deterministic M ∧ ∀ n (F : DNF n) (q : ℕ),
  2 ≤ q → let x := triples F ++ codeNat q
  let Z := (Finset.univ.filter (fun v : Cube n => dnfEval F v)).card
  outcome M x (poly a b (x.length+q)) (fun r => ∃ z, r.output = ratBits z ∧ approx Z z (1/q))
def TCS6629 : Prop := ∃ (M : TM) (a b : ℕ), Deterministic M ∧ ∀ n, 1 ≤ n →
  ∀ (A : Fin n → Fin n → ℚ) (ε : ℚ), (∀ i j, 0 ≤ A i j) → 0 < ε → ε < 1 →
  let x := unary n ++ table ratBits A ++ ratBits ε
  outcome M x (poly a b (x.length+⌈1/ε⌉₊)) (fun r => ∃ z, r.output = ratBits z ∧
    approx (∑ p : Equiv.Perm (Fin n), ∏ i, A i (p i)) z ε)

def perfect {n} (G : Graph n) (S : Finset (Arc n)) := (∀ e ∈ S, e.1 < e.2 ∧ G.Adj e.1 e.2) ∧
  ∀ i, (S.filter (fun e => i = e.1 ∨ i = e.2)).card = 1
def TCS6511 : Prop := detPoly (fun x r => ∀ n (G : Graph n) (R : Finset (Arc n)) (k : ℕ),
  Even n → k ≤ n/2 → (∀ e ∈ R, e.1 < e.2 ∧ G.Adj e.1 e.2) →
  x = graphBits G ++ table (fun b => [b]) (fun i j => decide ((i,j) ∈ R)) ++ codeNat k →
  correct (∃ S, perfect G S ∧ (S ∩ R).card = k) r)
def TCS6628 : Prop := by
  classical
  exact ∃ (M : TM) (a b : ℕ), ∀ n (G : Graph n) (ε : ℚ), 0 < ε → ε < 1 →
    let Z := (Finset.univ.filter (perfect G)).card
    let x := graphBits G ++ ratBits ε; let t := poly a b (x.length+⌈1/ε⌉₊)
    everyRun M x t (fun r => ∃ z : ℚ, 0 ≤ z ∧ r.output = ratBits z ∧ (Z = 0 → z = 0)) ∧
    3/4 ≤ chance M x t (fun r => ∃ z, r.output = ratBits z ∧ approx Z z ε)

def polyMember {m d} (M : Fin m → Fin d → ℚ) (b : Fin m → ℚ) (x : Fin d → ℝ) :=
  ∀ i, (∑ j, (M i j : ℝ)*x j) ≤ b i
def isVertex {d} (P : (Fin d → ℝ) → Prop) (v : Fin d → ℝ) :=
  P v ∧ ∀ x y, P x → P y → (∀ i, (x i+y i)/2 = v i) → x = y
def TCS7240 : Prop := ∃ (A : TM) (a c : ℕ), Deterministic A ∧ ∀ m d : ℕ, 1 ≤ m → 1 ≤ d →
  ∀ (M : Fin m → Fin d → ℚ) (b : Fin m → ℚ),
  let P := polyMember M b
  (∃ B : ℝ, ∀ x, P x → ∀ i, |x i| ≤ B) →
  let x := codeNat m ++ codeNat d ++ table ratBits M ++ (List.ofFn fun i => ratBits (b i)).flatten
  ∃ L : List (Fin d → ℚ), L.Nodup ∧
    (∀ v, isVertex P v ↔ ∃ q ∈ L, ∀ i, (q i : ℝ) = v i) ∧
    let y := listCode (fun q : Fin d → ℚ => (List.ofFn fun i => ratBits (q i)).flatten) L
    outcome A x (poly a c (x.length+y.length)) (fun r => r.output = y)

end
end Atlas500.GroupC
end


/- Source: Atlas500/GroupC/GeneratorMachine.lean -/
section
namespace Atlas500.GroupC.GeneratorMachine
open AtlasA

/-- The delimiter is distinct from either data bit. Blank and the two endmarkers are
read-only tape symbols and cannot be written to the output. -/
inductive Letter where | bit (b : Bool) | sep deriving DecidableEq
abbrev Text := List Letter
def bits (s : Bits) : Text := s.map Letter.bit
def ones (n : ℕ) : Text := List.replicate n (.bit true)
def fields (xs : List Text) : Text := List.intercalate [.sep] xs

inductive Read where | data (a : Letter) | left | right | blank
inductive Action (Q Γ Input Work : Type) where
  | halt
  | step (state : Q) (readMove : Input → Motion)
      (write : Work → Γ) (workMove : Work → Motion) (emit : Option Letter)

/-- All arguments to the transition function have finite types, giving one fixed
finite table. Symbol 0 is blank. Work tapes are indexed by natural numbers. -/
structure Machine (inputs : ℕ) where
  states : ℕ
  letters : ℕ
  tapes : ℕ
  transition : Fin (states+1) → (Fin inputs → Read) → (Fin tapes → Fin (letters+1)) →
    Action (Fin (states+1)) (Fin (letters+1)) (Fin inputs) (Fin tapes)

structure Config {k : ℕ} (M : Machine k) where
  q : Fin (M.states+1)
  pos : Fin k → ℕ
  head : Fin M.tapes → ℕ
  tape : Fin M.tapes → ℕ → Fin (M.letters+1)
  high : Fin M.tapes → ℕ
  outputRev : Text

def move (p : ℕ) : Motion → ℕ
  | .left => p-1 | .stay => p | .right => p+1

def readAt (marked : Bool) (x : Text) (p : ℕ) : Read :=
  if marked then
    if p = 0 then .left else (x[p-1]?.map Read.data).getD .right
  else (x[p]?.map Read.data).getD .blank

def run {k} (M : Machine k) (marked : Bool) (x : Fin k → Text) :
    ℕ → Config M → Option (Text × ℕ)
  | 0, _ => none
  | fuel+1, s =>
    match M.transition s.q (fun i => readAt marked (x i) (s.pos i)) (fun i => s.tape i (s.head i)) with
    | .halt => some (s.outputRev.reverse, (List.ofFn fun i => s.high i + 1).sum)
    | .step q readMove write workMove emit =>
      let head i := move (s.head i) (workMove i)
      run M marked x fuel {
        q, pos := fun i => if marked then min ((x i).length+1) (move (s.pos i) (readMove i))
                            else move (s.pos i) (readMove i)
        head, tape := fun i j => if j = s.head i then write i else s.tape i j
        high := fun i => max (s.high i) (head i)
        outputRev := match emit with | none => s.outputRev | some a => a :: s.outputRev }

def computes {k} (M : Machine k) (marked : Bool) (x : Fin k → Text) (time : ℕ)
    (out : Text) (space : Option ℕ := none) : Prop :=
  let initial : Config M := ⟨0, fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ => 0, []⟩
  ∃ cells, run M marked x time initial = some (out,cells) ∧ ∀ b, space = some b → 2*cells ≤ b

def single (M : Machine 1) (x : Text) (time : ℕ) (out : Text) :=
  computes M false (fun _ => x) time out

end Atlas500.GroupC.GeneratorMachine
end


/-- The TCS-6105 predicate from this collection of definitions. -/
noncomputable def TCS500_C_Machines := @Atlas500.GroupC.TCS6105


