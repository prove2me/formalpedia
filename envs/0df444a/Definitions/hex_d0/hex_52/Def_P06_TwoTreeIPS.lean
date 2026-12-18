-- Prove2me | Definitions.hex_d0.hex_52.Def_P06_TwoTreeIPS
-- name    : P06_TwoTreeIPS
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T07:19:13.453362+00:00
-- url     : https://prove2.me/theorems/d0526f09-682d-57b5-8b1e-3fe8c94fa477
-- title:
--   Masked clauses, deterministic two-tree paths and shared finite IPS DAGs over GF(2)
-- statement:
--   Ordered finite programs count inputs, constants, wires, additions and multiplications as nodes. A common bank provides replacements for original variables and generator slots. In each group, the two directed trees share their leaves. Their depth is max(1, ceil(log₂(max(1, active positions of that variable)))). Lexicographic indexing assigns active positions to leaves. Balanced directed paths give Boolean cycles and two-direction endpoint lifts; inactive literal factors are one. The reverse polynomial renames each vertex by its group, each edge slot by its source group Boolean slot, and each clause slot by its original index.
-- source:
--   P06 two-tree reduction, PathCircuitBridge.lean: P06TwoTreeCircuit.executableCircuitTranslation_bidirectional_IPS.

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Ring.Defs
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

section
namespace P06TwoTreeCircuit

/-- An instruction appended after `n` earlier nodes. -/
inductive Instruction (σ C : Type) : ℕ → Type where
  | input {n} : σ → Instruction σ C n
  | wire {n} : Fin n → Instruction σ C n
  | constant {n} : C → Instruction σ C n
  | add {n} : Fin n → Fin n → Instruction σ C n
  | mul {n} : Fin n → Fin n → Instruction σ C n

/-- Ordered instructions make every wire point strictly backwards. Inputs,
constants, wires, and arithmetic gates all occupy one counted node. -/
inductive OrderedProgram (σ C : Type) : ℕ → Type where
  | nil : OrderedProgram σ C 0
  | snoc {n} : OrderedProgram σ C n → Instruction σ C n →
      OrderedProgram σ C (n + 1)

namespace Instruction

def shift {σ C : Type} {n : ℕ} (m : ℕ) :
    Instruction σ C n → Instruction σ C (m + n)
  | .input i => .input i
  | .wire i => .wire (Fin.natAdd m i)
  | .constant c => .constant c
  | .add i j => .add (Fin.natAdd m i) (Fin.natAdd m j)
  | .mul i j => .mul (Fin.natAdd m i) (Fin.natAdd m j)

end Instruction

namespace OrderedProgram

/-- Run a shared DAG in a commutative semiring. Constants are interpreted by
an explicit semiring homomorphism into the evaluation ring. -/
def run {σ C R : Type} [CommSemiring C] [CommSemiring R] {n : ℕ}
    (p : OrderedProgram σ C n) (coeff : C →+* R) (ρ : σ → R) : Fin n → R :=
  match p with
  | .nil => Fin.elim0
  | .snoc p op =>
      Fin.lastCases
        (match op with
        | .input i => ρ i
        | .wire i => run p coeff ρ i
        | .constant c => coeff c
        | .add i j => run p coeff ρ i + run p coeff ρ j
        | .mul i j => run p coeff ρ i * run p coeff ρ j)
        (run p coeff ρ)

def append {σ C : Type} {n m : ℕ}
    (p : OrderedProgram σ C n) (q : OrderedProgram σ C m) :
    OrderedProgram σ C (n + m) :=
  match q with
  | .nil => by simpa using p
  | .snoc q op => .snoc (append p q) (op.shift n)

def substituteInstruction {σ τ C : Type} {r k : ℕ}
    (outputs : σ → Fin r) :
    Instruction σ C k → Instruction τ C (r + k)
  | .input s => .wire (Fin.castAdd k (outputs s))
  | .wire i => .wire (Fin.natAdd r i)
  | .constant c => .constant c
  | .add i j => .add (Fin.natAdd r i) (Fin.natAdd r j)
  | .mul i j => .mul (Fin.natAdd r i) (Fin.natAdd r j)

/-- Copy each source node after one shared replacement bank. -/
def substituteProgram {σ τ C : Type} {r m : ℕ}
    (replacements : OrderedProgram τ C r) (outputs : σ → Fin r) :
    OrderedProgram σ C m → OrderedProgram τ C (r + m)
  | .nil => by simpa using replacements
  | .snoc p op =>
      .snoc (substituteProgram replacements outputs p)
        (substituteInstruction outputs op)

end OrderedProgram

/-- Finite DAG with an explicit topologically ordered node sequence and output. -/
structure FiniteDAG (σ C : Type) where
  size : ℕ
  nodes : OrderedProgram σ C size
  output : Fin size

namespace FiniteDAG

def evalAt {σ C R : Type} [CommSemiring C] [CommSemiring R]
    (c : FiniteDAG σ C) (coeff : C →+* R) (ρ : σ → R) (i : Fin c.size) : R :=
  OrderedProgram.run c.nodes coeff ρ i

def eval {σ C R : Type} [CommSemiring C] [CommSemiring R]
    (c : FiniteDAG σ C) (coeff : C →+* R) (ρ : σ → R) : R :=
  evalAt c coeff ρ c.output

def substitute {σ τ C : Type} (bank : FiniteDAG τ C)
    (replacementOutput : σ → Fin bank.size) (source : FiniteDAG σ C) :
    FiniteDAG τ C :=
  ⟨bank.size + source.size,
    OrderedProgram.substituteProgram bank.nodes replacementOutput source.nodes,
    Fin.natAdd bank.size source.output⟩

end FiniteDAG

def familyNodeCount {τ C : Type} :
    (k : ℕ) → (Fin k → FiniteDAG τ C) → ℕ
  | 0, _ => 0
  | k + 1, family =>
      familyNodeCount k (fun i => family i.castSucc) +
        (family (Fin.last k)).size

structure PackedFamily (τ C : Type) (k : ℕ) where
  size : ℕ
  nodes : OrderedProgram τ C size
  output : Fin k → Fin size

def packFamily {τ C : Type} :
    (k : ℕ) → (Fin k → FiniteDAG τ C) → PackedFamily τ C k
  | 0, _ => ⟨0, .nil, Fin.elim0⟩
  | k + 1, family =>
      let earlier := packFamily k (fun i => family i.castSucc)
      let last := family (Fin.last k)
      ⟨earlier.size + last.size,
        OrderedProgram.append earlier.nodes last.nodes,
        Fin.lastCases (Fin.natAdd earlier.size last.output)
          (fun i => Fin.castAdd last.size (earlier.output i))⟩

/-- The count and shared bank for a family indexed by a finite sum. -/
def sumFamilyNodeCount {τ C : Type} {n m : ℕ}
    (family : Fin n ⊕ Fin m → FiniteDAG τ C) : ℕ :=
  familyNodeCount n (fun i => family (.inl i)) +
    familyNodeCount m (fun j => family (.inr j))

structure PackedSumFamily (τ C : Type) (n m : ℕ) where
  size : ℕ
  nodes : OrderedProgram τ C size
  output : Fin n ⊕ Fin m → Fin size

def packSumFamily {τ C : Type} {n m : ℕ}
    (family : Fin n ⊕ Fin m → FiniteDAG τ C) : PackedSumFamily τ C n m :=
  let left := packFamily n (fun i => family (.inl i))
  let right := packFamily m (fun j => family (.inr j))
  ⟨left.size + right.size,
    OrderedProgram.append left.nodes right.nodes,
    Sum.elim
      (fun i => Fin.castAdd right.size (left.output i))
      (fun j => Fin.natAdd left.size (right.output j))⟩

def substituteSumFamily {τ C : Type} {n m : ℕ}
    (family : Fin n ⊕ Fin m → FiniteDAG τ C)
    (source : FiniteDAG (Fin n ⊕ Fin m) C) : FiniteDAG τ C :=
  let bank := packSumFamily family
  ⟨bank.size + source.size,
    OrderedProgram.substituteProgram bank.nodes bank.output source.nodes,
    Fin.natAdd bank.size source.output⟩

abbrev F₂Circuit (α : Type) := FiniteDAG α (ZMod 2)

noncomputable def polynomialValue {α : Type} (c : F₂Circuit α) : MvPolynomial α (ZMod 2) :=
  c.eval (MvPolynomial.C) MvPolynomial.X

end P06TwoTreeCircuit

end

section
namespace P06CNFPullback

abbrev K := ZMod 2
abbrev Poly (α : Type*) := MvPolynomial α K

noncomputable section
/-- Maximum total exponent contributed by the `Y` slots in a source polynomial. -/
def sourceYDegree {n m : ℕ} (p : Poly (Sum (Fin n) (Fin m))) : ℕ :=
  p.support.sup fun e => ∑ j : Fin m, e (Sum.inr j)

end
end P06CNFPullback

end

section
open MvPolynomial

namespace P06CertificateComposition

noncomputable section

abbrev K := ZMod 2
abbrev Poly (α : Type*) := MvPolynomial α K

def zeroValues {α β : Type*} : α ⊕ β → Poly α :=
  Sum.elim X (fun _ => 0)

def generatorValues {α β : Type*} (gen : β → Poly α) : α ⊕ β → Poly α :=
  Sum.elim X gen

end
end P06CertificateComposition

end

section
open MvPolynomial

namespace P06TwoTree

abbrev K := ZMod 2
abbrev Source (N : Type*) := MvPolynomial (N ⊕ (N × N)) K
abbrev Target (N : Type*) := MvPolynomial N K

universe u

/-- An oriented path records the actual ordered edge endpoints. -/
inductive Path (N : Type u) : N → N → Type u
  | edge (u v : N) : Path N u v
  | join {u v w : N} : Path N u v → Path N v w → Path N u w

variable {N : Type*} {u v : N}

noncomputable section

def height : {a b : N} → Path N a b → ℕ
  | _, _, .edge _ _ => 0
  | _, _, .join l r => max (height l) (height r) + 1

/-- A finite arithmetic expression, with input nodes counted explicitly. -/
inductive Expr (N : Type*)
  | one : Expr N
  | var : (N ⊕ (N × N)) → Expr N
  | add : Expr N → Expr N → Expr N
  | mul : Expr N → Expr N → Expr N

def pathExpr : {a b : N} → Path N a b → Expr N
  | _, _, .edge a b => .var (Sum.inr (a, b))
  | _, _, .join (u := a) (w := c) l r =>
      .add (.mul (pathExpr l) (.add .one (.var (Sum.inl c))))
        (.mul (.var (Sum.inl a)) (pathExpr r))

/-- Every leaf of a path tree must be an allowed directed edge. -/
def UsesEdges (E : N → N → Prop) : {a b : N} → Path N a b → Prop
  | _, _, .edge a b => E a b
  | _, _, .join l r => UsesEdges E l ∧ UsesEdges E r

end
end P06TwoTree

end

section
namespace P06TwinGraph

/-- Internal nodes of the two trees and the identified leaves. -/
inductive Node where
  | down : List Bool → Node
  | up : List Bool → Node
  | leaf : List Bool → Node
  deriving DecidableEq

/-- Downward first tree, upward second tree, and one root-to-root implication. -/
inductive Edge (k : ℕ) : Node → Node → Prop
  | downInternal (p : List Bool) (b : Bool) (h : p.length + 1 < k) :
      Edge k (.down p) (.down (p ++ [b]))
  | downLeaf (p : List Bool) (b : Bool) (h : p.length + 1 = k) :
      Edge k (.down p) (.leaf (p ++ [b]))
  | upInternal (p : List Bool) (b : Bool) (h : p.length + 1 < k) :
      Edge k (.up (p ++ [b])) (.up p)
  | upLeaf (p : List Bool) (b : Bool) (h : p.length + 1 = k) :
      Edge k (.leaf (p ++ [b])) (.up p)
  | roots (h : 0 < k) : Edge k (.up []) (.down [])

def downParent (p : List Bool) : Node :=
  if p = [] then .up [] else .down p.dropLast

def upParent (p : List Bool) : Node :=
  if p = [] then .down [] else .up p.dropLast

def downChild (k : ℕ) (p : List Bool) (b : Bool) : Node :=
  if p.length + 1 < k then .down (p ++ [b]) else .leaf (p ++ [b])

def upChild (k : ℕ) (p : List Bool) (b : Bool) : Node :=
  if p.length + 1 < k then .up (p ++ [b]) else .leaf (p ++ [b])

/-- Exhaustive list of possible incident directed edges, of length at most three. -/
def incidentSlots (k : ℕ) : Node → List (Node × Node)
  | .down p => [(downParent p, .down p),
      (.down p, downChild k p false), (.down p, downChild k p true)]
  | .up p => [(.up p, upParent p),
      (upChild k p false, .up p), (upChild k p true, .up p)]
  | .leaf p => [(.down p.dropLast, .leaf p), (.leaf p, .up p.dropLast)]

/-- All Boolean words of exactly k bits. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

/-- All Boolean words of length strictly less than k. -/
def prefixes : ℕ → List (List Bool)
  | 0 => []
  | k + 1 => [] :: ((prefixes k).map (false :: ·) ++ (prefixes k).map (true :: ·))

theorem words_length (k : ℕ) : (words k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem words_sound (k : ℕ) (p : List Bool) (hp : p ∈ words k) : p.length = k := by
  induction k generalizing p with
  | zero => simpa [words] using hp
  | succ k ih =>
      simp only [words, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · simp [ih q hq]
      · simp [ih q hq]

theorem words_nodup (k : ℕ) : (words k).Nodup := by
  induction k with
  | zero => simp [words]
  | succ k ih =>
      simp only [words]
      apply List.Nodup.append
      · apply ih.map
        intro a b h
        exact List.cons.inj h |>.2
      · apply ih.map
        intro a b h
        exact List.cons.inj h |>.2
      · apply List.disjoint_left.mpr
        intro x hx hy
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨b, _, h⟩ := List.mem_map.mp hy
        cases h

theorem prefixes_length (k : ℕ) : (prefixes k).length + 1 = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [prefixes, List.length_cons, List.length_append, List.length_map, Nat.pow_succ]
      omega

def Valid (k : ℕ) : Node → Prop
  | .down p | .up p => p.length < k
  | .leaf p => p.length = k

def nodes (k : ℕ) : List Node :=
  (prefixes k).map Node.down ++ (prefixes k).map Node.up ++ (words k).map Node.leaf

theorem nodes_length (k : ℕ) : (nodes k).length + 2 = 3 * 2 ^ k := by
  have hp := prefixes_length k
  have hw := words_length k
  simp only [nodes, List.length_append, List.length_map]
  omega

/-- A linear-size list covering every directed implication edge. -/
def possibleEdges (k : ℕ) : List (Node × Node) :=
  (nodes k).flatMap (incidentSlots k)

/-- Choosing depth max(1, ceil(log₂ m)) provides enough leaves and O(m) vertices. -/
theorem tree_size_linear (m : ℕ) (hm : 0 < m) :
    let k := max 1 (Nat.clog 2 m)
    m ≤ 2 ^ k ∧ (nodes k).length + 2 ≤ 6 * m := by
  dsimp
  have hlo : m ≤ 2 ^ max 1 (Nat.clog 2 m) :=
    (Nat.le_pow_clog (by decide) m).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))
  have hhi : 2 ^ max 1 (Nat.clog 2 m) ≤ 2 * m := by
    by_cases hm1 : m = 1
    · subst m
      simp [Nat.clog]
    · have hm2 : 1 < m := by omega
      have hc : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by decide) hm2
      rw [max_eq_right hc]
      have hp : 2 ^ (Nat.clog 2 m - 1) < m := by
        simpa [Nat.pred_eq_sub_one] using
          (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hm2)
      have he : 2 ^ Nat.clog 2 m = 2 ^ (Nat.clog 2 m - 1) * 2 := by
        conv_lhs => rw [← Nat.sub_add_cancel hc]
        rw [Nat.pow_succ]
      rw [he]
      omega
  constructor
  · exact hlo
  · rw [nodes_length]
    omega

end P06TwinGraph

end

section
open MvPolynomial P06TwoTree

namespace P06TwoTreeClause

variable {N : Type*}
noncomputable section

abbrev ClauseSource (N : Type*) := MvPolynomial ((N ⊕ (N × N)) ⊕ Unit) K

def targetLiteral (v : N) (neg : Bool) : Target N :=
  if neg then 1 + X v else X v

end
end P06TwoTreeClause

end

section
open MvPolynomial

namespace P06TwoTreeCombined

open P06TwinGraph P06TwoTree P06TwoTreeClause
def mapPath {A B : Type*} (f : A → B) :
    {a b : A} → Path A a b → Path B (f a) (f b)
  | _, _, .edge a b => .edge (f a) (f b)
  | _, _, .join l r => .join (mapPath f l) (mapPath f r)

/-- Different source variables use disjoint, independently sized two-tree gadgets. -/
def groupedEdge {G : Type*} (depth : G → ℕ) (a b : G × Node) : Prop :=
  a.1 = b.1 ∧ Edge (depth a.1) a.2 b.2

end P06TwoTreeCombined

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwinGraph P06TwoTreeCombined

namespace P06GlobalSlots

noncomputable section

variable {N : Type*} {c : ℕ}

abbrev GlobalSource (N : Type*) (c : ℕ) :=
  MvPolynomial (N ⊕ ((N × N) ⊕ Fin c)) K

def globalValues (clauses : Fin c → Target N) : N ⊕ ((N × N) ⊕ Fin c) → Target N :=
  Sum.elim X (Sum.elim (fun e => X e.1 * (1 + X e.2)) clauses)

def Allowed (E : N → N → Prop) (p : GlobalSource N c) : Prop :=
  ∀ e : N × N, Sum.inr (Sum.inl e) ∈ p.vars → E e.1 e.2

end
end P06GlobalSlots

end

section
namespace P06OccurrenceBound

noncomputable section

def maxDepth {n : ℕ} (depth : Fin n → ℕ) : ℕ := Finset.univ.sup depth

end
end P06OccurrenceBound

end

section
open P06TwoTree P06TwinGraph P06OccurrenceBound

namespace P06ActiveAllocation

noncomputable section

/-- A position counts as a literal occurrence only when its mask is active. -/
def ActivePosition {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) :=
  {p : Fin c × Fin 3 // active p.1 p.2 = true ∧ vars p.1 p.2 = g}

instance activePositionFintype {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) :
    Fintype (ActivePosition vars active g) := by
  classical
  unfold ActivePosition
  infer_instance

def ActiveLiteralPosition {c : ℕ} (active : Fin c → Fin 3 → Bool) :=
  {p : Fin c × Fin 3 // active p.1 p.2 = true}

instance activeLiteralFintype {c : ℕ} (active : Fin c → Fin 3 → Bool) :
    Fintype (ActiveLiteralPosition active) := by
  classical
  unfold ActiveLiteralPosition
  infer_instance

def activeSlotsFor {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) : ℕ :=
  max 1 (Fintype.card (ActivePosition vars active g))

def activeLiteralCount {c : ℕ} (active : Fin c → Fin 3 → Bool) : ℕ :=
  Fintype.card (ActiveLiteralPosition active)

abbrev Var (n : ℕ) := Fin n × Node

def activeOccurrenceVertex {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool) (p : Fin c × Fin 3) : Var n :=
  (vars p.1 p.2, .leaf (clone p.1 p.2))

/-- Active original clause occurrences, omitting every masked-out position. -/
def activeClauseOccurrences {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool) (active : Fin c → Fin 3 → Bool)
    (v : Var n) : Finset (Fin c × Fin 3) :=
  Finset.univ.filter (fun p => active p.1 p.2 = true ∧
    activeOccurrenceVertex vars clone p = v)

end
end P06ActiveAllocation

end

section
open P06TwoTree P06TwinGraph P06OccurrenceBound P06ActiveAllocation

namespace P06ExecutableActiveAllocation

/-- Deterministic lexicographic enumeration: clause index first, then position. -/
def activePositionList {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) : List (Fin c × Fin 3) :=
  (List.finRange c).flatMap fun j =>
    ((List.finRange 3).filter fun i => active j i && decide (vars j i = g)).map
      fun i => (j, i)

def executableActiveSlotsFor {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) : ℕ :=
  max 1 (activePositionList vars active g).length

def executableDepth {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) : ℕ :=
  max 1 (Nat.clog 2 (executableActiveSlotsFor vars active g))

def executableActiveCount {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) : ℕ :=
  ∑ g : Fin n, (activePositionList vars active g).length

private theorem activePositionList_mem {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool)
    (g : Fin n) (p : Fin c × Fin 3) :
    p ∈ activePositionList vars active g ↔
      active p.1 p.2 = true ∧ vars p.1 p.2 = g := by
  rcases p with ⟨j, i⟩
  simp [activePositionList, Bool.and_eq_true, decide_eq_true_eq]

private theorem activePositionList_nodup {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool) (g : Fin n) :
    (activePositionList vars active g).Nodup := by
  unfold activePositionList
  rw [List.nodup_flatMap]
  constructor
  · intro j hj
    apply List.Nodup.map
    · intro i i' h
      exact (Prod.mk.inj h).2
    · exact (List.nodup_finRange 3).filter _
  · have hpair : List.Pairwise (fun j j' : Fin c => j ≠ j') (List.finRange c) :=
      (List.nodup_iff_pairwise_ne).mp (List.nodup_finRange c)
    refine List.Pairwise.imp ?_ hpair
    intro j j' hne
    apply List.disjoint_left.mpr
    intro p hp hp'
    rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
    rcases List.mem_map.mp hp' with ⟨i', hi', heq⟩
    apply hne
    exact (congrArg Prod.fst heq).symm

private theorem activePositionList_length {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool) (g : Fin n) :
    (activePositionList vars active g).length = Fintype.card (ActivePosition vars active g) := by
  classical
  let L := activePositionList vars active g
  have hn := activePositionList_nodup vars active g
  let e : Fin L.length ≃ ActivePosition vars active g :=
    { toFun := fun i => ⟨L.get i, (activePositionList_mem vars active g (L.get i)).mp
        (List.get_mem L i)⟩
      invFun := fun p => ⟨L.idxOf p.1, List.idxOf_lt_length_of_mem
        ((activePositionList_mem vars active g p.1).mpr p.2)⟩
      left_inv := by
        intro i
        apply Fin.ext
        exact List.get_idxOf hn i
      right_inv := by
        intro p
        apply Subtype.ext
        have hi := List.idxOf_lt_length_of_mem
          ((activePositionList_mem vars active g p.1).mpr p.2)
        have hget := List.getElem_idxOf hi
        simpa using hget }
  have hc := Fintype.card_congr e
  simpa [L] using hc

theorem executableActiveSlotsFor_eq {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool) (g : Fin n) :
    executableActiveSlotsFor vars active g = activeSlotsFor vars active g := by
  unfold executableActiveSlotsFor activeSlotsFor
  rw [activePositionList_length]

def activePositionIndex {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) (p : Fin c × Fin 3)
    (hp : active p.1 p.2 = true ∧ vars p.1 p.2 = g) :
    Fin (words (executableDepth vars active g)).length := by
  let L := activePositionList vars active g
  let k := executableDepth vars active g
  have hmem : p ∈ L := (activePositionList_mem vars active g p).2 hp
  have hrank : L.idxOf p < L.length := List.idxOf_lt_length_of_mem hmem
  have hlen : L.length ≤ executableActiveSlotsFor vars active g := by
    dsimp [L, executableActiveSlotsFor]
    exact Nat.le_max_right _ _
  have hsize := (tree_size_linear (executableActiveSlotsFor vars active g)
    (by dsimp [executableActiveSlotsFor]; omega)).1
  have hwords : (words k).length = 2 ^ k := words_length k
  refine ⟨L.idxOf p, ?_⟩
  rw [hwords]
  calc
    L.idxOf p < L.length := hrank
    _ ≤ executableActiveSlotsFor vars active g := hlen
    _ ≤ 2 ^ k := by simpa [k, executableDepth] using hsize

theorem activePositionIndex_injective {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool)
    (g : Fin n) (p q : Fin c × Fin 3)
    (hp : active p.1 p.2 = true ∧ vars p.1 p.2 = g)
    (hq : active q.1 q.2 = true ∧ vars q.1 q.2 = g)
    (h : activePositionIndex vars active g p hp =
      activePositionIndex vars active g q hq) : p = q := by
  let L := activePositionList vars active g
  have hpmem : p ∈ L := (activePositionList_mem vars active g p).2 hp
  have hval := congrArg Fin.val h
  have hidx : L.idxOf p = L.idxOf q := by
    simpa [activePositionIndex, L] using hval
  exact (List.idxOf_inj (l := L) (x := p) (y := q) hpmem).mp hidx

/-- Equality of finite words at two depths identifies their bounded indices;
the depth equality is eliminated only after the group variables are abstract. -/
theorem words_get_index_val_eq {n : ℕ} (depth : Fin n → ℕ)
    {g g' : Fin n} (hg : g = g')
    (ip : Fin (words (depth g)).length)
    (iq : Fin (words (depth g')).length)
    (hget : (words (depth g)).get ip = (words (depth g')).get iq) :
    ip.val = iq.val := by
  cases hg
  exact congrArg Fin.val ((words_nodup (depth g)).injective_get hget)

def executableRepresentative {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) (g : Fin n) : List Bool :=
  (words (executableDepth vars active g)).get
    ⟨0, by rw [words_length]; exact pow_pos (by decide : 0 < (2 : ℕ)) _⟩

def executableClone {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active : Fin c → Fin 3 → Bool) (j : Fin c) (i : Fin 3) : List Bool :=
  if h : active j i = true then
    (words (executableDepth vars active (vars j i))).get
      (activePositionIndex vars active (vars j i) (j, i) ⟨h, rfl⟩)
  else executableRepresentative vars active (vars j i)

/-- Active occurrences map injectively to their actual word/leaf values. -/
theorem executableOccurrence_injective {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool) :
    Function.Injective (fun p : ActiveLiteralPosition active =>
      activeOccurrenceVertex vars (fun j i => executableClone vars active j i) p.1) := by
  intro p q hpq
  apply Subtype.ext
  have hvar : vars p.1.1 p.1.2 = vars q.1.1 q.1.2 := by
    simpa [activeOccurrenceVertex] using congrArg Prod.fst hpq
  have hclone : executableClone vars active p.1.1 p.1.2 =
      executableClone vars active q.1.1 q.1.2 := by
    have hsnd := congrArg Prod.snd hpq
    simpa [activeOccurrenceVertex] using Node.leaf.inj hsnd
  have hget :
      (words (executableDepth vars active (vars p.1.1 p.1.2))).get
          (activePositionIndex vars active (vars p.1.1 p.1.2) p.1
            ⟨p.2, rfl⟩) =
      (words (executableDepth vars active (vars q.1.1 q.1.2))).get
          (activePositionIndex vars active (vars q.1.1 q.1.2) q.1
            ⟨q.2, rfl⟩) := by
    simpa [executableClone, p.2, q.2] using hclone
  have hidx := words_get_index_val_eq
    (fun g => executableDepth vars active g) hvar
    (activePositionIndex vars active (vars p.1.1 p.1.2) p.1 ⟨p.2, rfl⟩)
    (activePositionIndex vars active (vars q.1.1 q.1.2) q.1 ⟨q.2, rfl⟩)
    hget
  have hidx' :
      (activePositionList vars active (vars q.1.1 q.1.2)).idxOf p.1 =
        (activePositionList vars active (vars q.1.1 q.1.2)).idxOf q.1 := by
    simpa [activePositionIndex, hvar] using hidx
  have hpmem : p.1 ∈ activePositionList vars active (vars q.1.1 q.1.2) :=
    (activePositionList_mem vars active (vars q.1.1 q.1.2) p.1).2
      ⟨p.2, hvar⟩
  exact (List.idxOf_inj (l := activePositionList vars active (vars q.1.1 q.1.2))
    (x := p.1) (y := q.1) hpmem).mp hidx'

theorem executable_allocation_spec {n c : ℕ}
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool) :
    (∀ g, executableDepth vars active g =
      max 1 (Nat.clog 2 (activeSlotsFor vars active g))) ∧
    (∀ g, 0 < executableDepth vars active g ∧
      (executableRepresentative vars active g).length = executableDepth vars active g ∧
      (nodes (executableDepth vars active g)).length + 2 ≤
        6 * activeSlotsFor vars active g) ∧
    (∀ j i, (executableClone vars active j i).length =
      executableDepth vars active (vars j i)) ∧
    Function.Injective (fun p : ActiveLiteralPosition active =>
      activeOccurrenceVertex vars (fun j i => executableClone vars active j i) p.1) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    simp [executableDepth, executableActiveSlotsFor_eq]
  · intro g
    have hslotsPos : 0 < executableActiveSlotsFor vars active g :=
      Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _)
    have hsize := tree_size_linear (executableActiveSlotsFor vars active g) hslotsPos
    refine ⟨?_, ?_, ?_⟩
    · dsimp [executableDepth]
      omega
    · unfold executableRepresentative
      exact words_sound (executableDepth vars active g) _
        (List.get_mem (words (executableDepth vars active g))
          ⟨0, by rw [words_length]; exact pow_pos (by decide : 0 < (2 : ℕ)) _⟩)
    · change ((nodes (max 1 (Nat.clog 2
        (executableActiveSlotsFor vars active g)))).length + 2 ≤
        6 * activeSlotsFor vars active g)
      rw [← executableActiveSlotsFor_eq vars active g]
      exact hsize.2
  · intro j i
    by_cases ha : active j i = true
    · unfold executableClone
      simp only [dif_pos ha]
      exact words_sound (executableDepth vars active (vars j i)) _
        (List.get_mem _ _)
    · simp only [executableClone, dif_neg ha]
      unfold executableRepresentative
      exact words_sound (executableDepth vars active (vars j i)) _
        (List.get_mem (words (executableDepth vars active (vars j i)))
          ⟨0, by rw [words_length]; exact pow_pos (by decide : 0 < (2 : ℕ)) _⟩)
  · exact executableOccurrence_injective vars active


end P06ExecutableActiveAllocation

end

section
open P06TwinGraph P06TwoTree P06TwoTreeCombined

namespace P06DeterministicPath

set_option maxHeartbeats 300000

def castPathEnd {A : Type*} {a b c : A} (p : Path A a b) (h : b = c) : Path A a c :=
  Eq.mp (congrArg (Path A a) h) p

def castPathStart {A : Type*} {a b c : A} (p : Path A b c) (h : a = b) : Path A a c :=
  Eq.mp (congrArg (fun x => Path A x c) h.symm) p

/-- Executable binary recursion on an edge-indexed node sequence. -/
def balancedPathBuild (E : Node → Node → Prop) (f : ℕ → Node) :
    (h start n : ℕ) → (hn : 0 < n) → (hbound : n ≤ 2 ^ h) →
    (hedges : ∀ i, start ≤ i → i < start + n → E (f i) (f (i + 1))) →
    Path Node (f start) (f (start + n))
  | 0, start, n, hn, hbound, hedges => by
      have hn1 : n = 1 := by simp at hbound; omega
      subst n
      exact Path.edge (f start) (f (start + 1))
  | h + 1, start, n, hn, hbound, hedges => by
      by_cases hsmall : n ≤ 2 ^ h
      · exact balancedPathBuild E f h start n hn hsmall hedges
      · let m := 2 ^ h
        have hm : 0 < m := by dsimp [m]; exact pow_pos (by decide : 0 < (2 : ℕ)) h
        have hpow : 2 ^ (h + 1) = m + m := by simp [m, pow_succ, Nat.mul_two]
        have hlt : m < n := by simpa [m] using Nat.lt_of_not_ge hsmall
        have hrest : 0 < n - m ∧ n - m ≤ 2 ^ h := by
          rw [hpow] at hbound
          constructor <;> dsimp [m] at * <;> omega
        let l := balancedPathBuild E f h start m hm (by simp [m])
          (fun i hi hj => hedges i hi (by omega))
        let r := balancedPathBuild E f h (start + m) (n - m) hrest.1 hrest.2
          (fun i hi hj => hedges i (by omega) (by omega))
        have hend : start + m + (n - m) = start + n := by omega
        have hEnd : f (start + m + (n - m)) = f (start + n) := congrArg f hend
        exact castPathEnd (Path.join l r) hEnd

def leafRouteNode (k : ℕ) (p q : List Bool) (i : ℕ) : Node :=
  if i = 0 then .leaf p
  else if i ≤ k then .up (p.take (k - i))
  else if i ≤ 2 * k then .down (q.take (i - (k + 1)))
  else .leaf q

/-- The explicit route is p upward to the up-root, across the root edge, then
downward to q. -/
def leafRouteNodes (k : ℕ) (p q : List Bool) : List Node :=
  (List.range (2 * k + 2)).map (leafRouteNode k p q)
def leafRouteNodeFromList (k : ℕ) (p q : List Bool) (i : ℕ) : Node :=
  if hi : i < 2 * k + 2 then
    (leafRouteNodes k p q).get ⟨i, by simp [leafRouteNodes]; omega⟩
  else leafRouteNode k p q i

theorem leafRouteNodeFromList_eq (k : ℕ) (p q : List Bool) (i : ℕ) :
    leafRouteNodeFromList k p q i = leafRouteNode k p q i := by
  by_cases hi : i < 2 * k + 2
  · simp [leafRouteNodeFromList, hi, leafRouteNodes]
  · simp [leafRouteNodeFromList, hi]


private theorem take_prefix_length {l : List Bool} {m : ℕ} (hm : m ≤ l.length) :
    (l.take m).length = m := by
  simp [List.length_take, Nat.min_eq_left hm]

private theorem take_prefix_step (l : List Bool) (m : ℕ) (hm : m < l.length) :
    l.take m ++ [l[m]] = l.take (m + 1) :=
  List.take_concat_get' l m hm

private theorem full_prefix_last {l : List Bool} {k : ℕ} (hl : l.length = k)
    (hk : 0 < k) :
    l.take (k - 1) ++ [l[k - 1]] = l := by
  have hm : k - 1 < l.length := by rw [hl]; omega
  have hs := take_prefix_step l (k - 1) hm
  have hk' : k - 1 + 1 = k := by omega
  rw [hk'] at hs
  simpa [hl] using hs

theorem leafRouteNode_edge {k : ℕ} {p q : List Bool}
    (hp : p.length = k) (hq : q.length = k) (hk : 0 < k)
    (i : ℕ) (hi : i < 2 * k + 1) :
    Edge k (leafRouteNode k p q i) (leafRouteNode k p q (i + 1)) := by
  by_cases hi0 : i = 0
  · subst i
    have h1 : 1 ≤ k := by omega
    have hpref := full_prefix_last hp hk
    have hlen : (p.take (k - 1)).length + 1 = k := by
      rw [take_prefix_length]
      · omega
      · rw [hp]
        omega
    simp [leafRouteNode, show 1 ≤ k by omega]
    have hsource : Node.leaf p =
        Node.leaf (p.take (k - 1) ++ [p[k - 1]]) := congrArg Node.leaf hpref.symm
    rw [hsource]
    exact Edge.upLeaf (p.take (k - 1)) p[k - 1] hlen
  · by_cases hiUp : i < k
    · let m := k - i - 1
      have hm : m < p.length := by rw [hp]; dsimp [m]; omega
      have hstep := take_prefix_step p m hm
      have hcur : k - i = m + 1 := by dsimp [m]; omega
      have hnext : k - (i + 1) = m := by dsimp [m]; omega
      have hlen : (p.take m).length + 1 < k := by
        rw [take_prefix_length]
        · dsimp [m]
          omega
        · rw [hp]
          dsimp [m]
          omega
      have hiNe : i + 1 ≠ 0 := by omega
      have hiNext : i + 1 ≤ k := by omega
      simp [leafRouteNode, hi0, hiNe, show i ≤ k by omega, hiNext]
      rw [hcur, hnext, ← hstep]
      exact Edge.upInternal (p.take m) p[m] hlen
    · by_cases hir : i = k
      · subst i
        have hnextle : k + 1 ≤ 2 * k := by omega
        simp [leafRouteNode, show k ≠ 0 by omega,
          show ¬ (k + 1 ≤ k) by omega, hnextle]
        exact Edge.roots hk
      · by_cases hfinal : i = 2 * k
        · subst i
          have hqref := full_prefix_last hq hk
          have hlen : (q.take (k - 1)).length + 1 = k := by
            rw [take_prefix_length (by rw [hq]; omega)]
            omega
          have hcur : 2 * k - (k + 1) = k - 1 := by omega
          have hsource : Node.leaf q =
              Node.leaf (q.take (k - 1) ++ [q[k - 1]]) := congrArg Node.leaf hqref.symm
          simp [leafRouteNode, hcur, show 2 * k ≠ 0 by omega,
            show ¬ (2 * k ≤ k) by omega, show ¬ (2 * k < k) by omega,
            show ¬ (2 * k + 1 ≤ 2 * k) by omega]
          rw [hsource]
          exact Edge.downLeaf (q.take (k - 1)) q[k - 1] hlen
        · let m := i - (k + 1)
          have hbounds : k < i ∧ i < 2 * k := by omega
          have hm : m < q.length := by rw [hq]; dsimp [m]; omega
          have hstep := take_prefix_step q m hm
          have hcur : i - (k + 1) = m := rfl
          have hnext : i - k = m + 1 := by dsimp [m]; omega
          have hlen : (q.take m).length + 1 < k := by
            rw [take_prefix_length]
            · dsimp [m]
              omega
            · rw [hq]
              dsimp [m]
              omega
          have htarget : i + 1 ≤ 2 * k := by omega
          have hiNe : i + 1 ≠ 0 := by omega
          simp [leafRouteNode, hi0, hiNe, show ¬ (i ≤ k) by omega,
            show ¬ (i + 1 ≤ k) by omega,
            show i ≤ 2 * k by omega, show i + 1 ≤ 2 * k by omega]
          rw [hcur, hnext, ← hstep]
          exact Edge.downInternal (q.take m) q[m] hlen

/-- Deterministic route constructor: indexed list recursion creates the actual `Path`. -/
def deterministicLeafPath {k : ℕ} (p q : List Bool)
    (hp : p.length = k) (hq : q.length = k) (hk : 0 < k) :
    Path Node (.leaf p) (.leaf q) := by
  let f := leafRouteNodeFromList k p q
  have hroute (i : ℕ) (hi : i < 2 * k + 1) :
      Edge k (f i) (f (i + 1)) := by
    simpa [f, leafRouteNodeFromList_eq] using leafRouteNode_edge hp hq hk i hi
  let raw := balancedPathBuild (Edge k) f (Nat.clog 2 (2 * k + 1))
    0 (2 * k + 1) (by omega) (Nat.le_pow_clog (by decide) (2 * k + 1))
    (fun i _ hi => hroute i (by omega))
  have hstart : f 0 = .leaf p := by
    simp [f, leafRouteNodeFromList_eq, leafRouteNode]
  have hend : f (0 + (2 * k + 1)) = .leaf q := by
    have hnotup : ¬ (2 * k + 1 ≤ k) := by omega
    have hnotdown : ¬ (2 * k + 1 ≤ 2 * k) := by omega
    simp [f, leafRouteNodeFromList_eq, leafRouteNode, hnotup, hnotdown]
  exact castPathEnd (castPathStart raw hstart.symm) hend

end P06DeterministicPath

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwoTreeCombined P06TwinGraph

namespace P06TwoTreeMask

noncomputable section

variable {N : Type*}

/-- A position outside the narrow clause contributes the multiplicative identity,
not a placeholder variable. -/
def maskedTargetFactor (active : Bool) (v : N) (sign : Bool) : Target N :=
  if active then targetLiteral v sign else 1

def maskProduct (active : Fin 3 → Bool) (v : Fin 3 → N)
    (sign : Fin 3 → Bool) : Target N :=
  maskedTargetFactor (active 0) (v 0) (sign 0) *
    maskedTargetFactor (active 1) (v 1) (sign 1) *
    maskedTargetFactor (active 2) (v 2) (sign 2)

end
end P06TwoTreeMask

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwinGraph
open P06TwoTreeCombined P06GlobalSlots P06CertificateComposition
open P06TwoTreeMask P06OccurrenceBound P06ActiveAllocation

namespace P06MaskedFullCertificate

noncomputable section

abbrev Var (n : ℕ) := Fin n × Node
abbrev Slot (n c : ℕ) := (Var n × Var n) ⊕ Fin c

def representative {n : ℕ} (rep : Fin n → List Bool) (i : Fin n) : Var n :=
  (i, .leaf (rep i))

def maskedOldGenerator {n c m : ℕ} (kind : Fin m → Fin n ⊕ Fin c)
    (vars : Fin c → Fin 3 → Fin n) (active : Fin c → Fin 3 → Bool)
    (sign : Fin c → Fin 3 → Bool) (j : Fin m) : Target (Fin n) :=
  match kind j with
  | .inl i => X i * (1 + X i)
  | .inr k => maskProduct (active k) (vars k) (sign k)

def maskedCloneGenerator {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool) (active : Fin c → Fin 3 → Bool)
    (sign : Fin c → Fin 3 → Bool) (j : Fin c) : Target (Var n) :=
  maskProduct (active j) (fun i => (vars j i, Node.leaf (clone j i))) (sign j)

def maskedNewGenerator {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool) (active : Fin c → Fin 3 → Bool)
    (sign : Fin c → Fin 3 → Bool) : Slot n c → Target (Var n) :=
  Sum.elim (fun e => X e.1 * (1 + X e.2))
    (maskedCloneGenerator vars clone active sign)
end
end P06MaskedFullCertificate

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwinGraph
open P06TwoTreeCombined P06GlobalSlots P06CertificateComposition P06TwoTreeMask

set_option maxHeartbeats 1000000

namespace P06FiniteSupport

noncomputable section
/-- Finite-node support of a grouped global source polynomial. -/
def GlobalFiniteNodes {n c : ℕ} (depth : Fin n → ℕ)
    (p : GlobalSource (Fin n × Node) c) : Prop :=
  ∀ v : Fin n × Node, Sum.inl v ∈ p.vars → v.2 ∈ nodes (depth v.1)

end
end P06FiniteSupport

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwinGraph
open P06TwoTreeCombined P06GlobalSlots

namespace P06TwoTreeReverse

noncomputable section

abbrev OldSource (n c : ℕ) := MvPolynomial (Fin n ⊕ (Fin n ⊕ Fin c)) K
abbrev NewVar (n : ℕ) := Fin n × Node

def oldZero {n c : ℕ} : Fin n ⊕ (Fin n ⊕ Fin c) → Target (Fin n) :=
  Sum.elim X (fun _ => 0)

def reverseVariable {n c : ℕ} :
    NewVar n ⊕ ((NewVar n × NewVar n) ⊕ Fin c) → Fin n ⊕ (Fin n ⊕ Fin c) :=
  Sum.elim (fun v => Sum.inl v.1)
    (Sum.elim (fun e => Sum.inr (Sum.inl e.1.1)) (fun j => Sum.inr (Sum.inr j)))

def reverseCertificate {n c : ℕ} (S : GlobalSource (NewVar n) c) : OldSource n c :=
  MvPolynomial.rename reverseVariable S

end
end P06TwoTreeReverse

end

section
open MvPolynomial P06TwoTree P06TwoTreeClause P06TwinGraph
open P06TwoTreeCombined P06GlobalSlots P06TwoTreeReverse P06TwoTreeMask

namespace P06MaskedReverse

noncomputable section

def oldValues {n c : ℕ} (vars : Fin c → Fin 3 → Fin n)
    (active sign : Fin c → Fin 3 → Bool) :
    Fin n ⊕ (Fin n ⊕ Fin c) → Target (Fin n) :=
  Sum.elim X <| Sum.elim (fun i => X i * (1 + X i))
    (fun j => maskProduct (active j) (vars j) (sign j))

end
end P06MaskedReverse

end

section
open MvPolynomial

namespace P06TwoTreeCircuit
open P06TwoTree P06TwinGraph

noncomputable section

variable {N : Type}
variable {α : Type}

/-- One-node representations of leaves. -/
def inputCircuit {α : Type} (x : α) : F₂Circuit α :=
  ⟨1, OrderedProgram.snoc OrderedProgram.nil (.input x), Fin.last 0⟩

def oneCircuit {α : Type} : F₂Circuit α :=
  ⟨1, OrderedProgram.snoc OrderedProgram.nil (.constant 1), Fin.last 0⟩

/-- Binary arithmetic nodes append after the two shared operand DAGs. -/
def addCircuit {α : Type} (a b : F₂Circuit α) : F₂Circuit α :=
  ⟨a.size + b.size + 1,
    OrderedProgram.snoc (OrderedProgram.append a.nodes b.nodes)
      (.add (Fin.castAdd b.size a.output) (Fin.natAdd a.size b.output)),
    Fin.last (a.size + b.size)⟩

def mulCircuit {α : Type} (a b : F₂Circuit α) : F₂Circuit α :=
  ⟨a.size + b.size + 1,
    OrderedProgram.snoc (OrderedProgram.append a.nodes b.nodes)
      (.mul (Fin.castAdd b.size a.output) (Fin.natAdd a.size b.output)),
    Fin.last (a.size + b.size)⟩

def zeroCircuit {α : Type} : F₂Circuit α :=
  addCircuit oneCircuit oneCircuit

def compileExprMapped {N τ : Type}
    (f : N ⊕ (N × N) → τ) : P06TwoTree.Expr N → F₂Circuit τ
  | .one => oneCircuit
  | .var x => inputCircuit (f x)
  | .add a b => addCircuit (compileExprMapped f a) (compileExprMapped f b)
  | .mul a b => mulCircuit (compileExprMapped f a) (compileExprMapped f b)

/-- Compile both directed path witnesses and share their arithmetic DAG. -/
def equalityLiftCircuit {x y : N} (f : N ⊕ (N × N) → α)
    (forward : Path N x y) (backward : Path N y x) : F₂Circuit α :=
  addCircuit (compileExprMapped f (P06TwoTree.pathExpr forward))
    (compileExprMapped f (P06TwoTree.pathExpr backward))

/-- A path-certificate slot is a real compiled DAG, with its exact renamed polynomial. -/
def booleanSlotCircuit {x : N} (f : N ⊕ (N × N) → α) (p : Path N x x) : F₂Circuit α :=
  compileExprMapped f (P06TwoTree.pathExpr p)

def balancedLeafPath (k : ℕ) (p q : List Bool)
    (hp : p.length = k) (hq : q.length = k) (hk : 0 < k) :
    Path Node (.leaf p) (.leaf q) :=
  P06DeterministicPath.deterministicLeafPath p q hp hq hk

abbrev ClauseVars (N : Type) := (N ⊕ (N × N)) ⊕ Unit

/-- A Boolean source factor maps to either its literal or the identity node. -/
def sourceFactorCircuit {N τ : Type} (f : ClauseVars N → τ)
    (active : Bool) (v : N) (sign : Bool) : F₂Circuit τ :=
  if active then
    if sign then addCircuit oneCircuit (inputCircuit (f (.inl (.inl v))))
    else inputCircuit (f (.inl (.inl v)))
  else oneCircuit

def mul3Circuit {α : Type} (a b c : F₂Circuit α) : F₂Circuit α :=
  mulCircuit (mulCircuit a b) c

def maskedClauseLiftCircuit {N τ : Type}
    (f : ClauseVars N → τ)
    (old clone : Fin 3 → N) (active sign : Fin 3 → Bool)
    (H : Fin 3 → F₂Circuit τ) : F₂Circuit τ :=
  let t0 := mul3Circuit (H 0)
    (sourceFactorCircuit f (active 1) (clone 1) (sign 1))
    (sourceFactorCircuit f (active 2) (clone 2) (sign 2))
  let t1 := mul3Circuit
    (sourceFactorCircuit f (active 0) (old 0) (sign 0)) (H 1)
    (sourceFactorCircuit f (active 2) (clone 2) (sign 2))
  let t2 := mul3Circuit
    (sourceFactorCircuit f (active 0) (old 0) (sign 0))
    (sourceFactorCircuit f (active 1) (old 1) (sign 1)) (H 2)
  addCircuit (addCircuit (addCircuit (inputCircuit (f (.inr ()))) t0) t1) t2

/-- Compose the three actual two-direction equality witnesses into the masked
three-position clause lift; inactive literals are compiled as constant one. -/
def maskedClausePathsCircuit {N τ : Type}
    (f : ClauseVars N → τ) (old clone : Fin 3 → N)
    (active sign : Fin 3 → Bool)
    (forward : ∀ i, Path N (old i) (clone i))
    (backward : ∀ i, Path N (clone i) (old i)) : F₂Circuit τ :=
  maskedClauseLiftCircuit f old clone active sign
    (fun i => if active i then
      equalityLiftCircuit (fun v => f (.inl v)) (forward i) (backward i)
      else zeroCircuit)

abbrev GlobalPathVars (G : Type) (c : ℕ) := G ⊕ ((G × G) ⊕ Fin c)

def globalPathVariable {G : Type} {c : ℕ} :
    G ⊕ (G × G) → GlobalPathVars G c
  | .inl v => .inl v
  | .inr e => .inr (.inl e)

def globalClauseVariable {G : Type} {c : ℕ} (j : Fin c) :
    ClauseVars G → GlobalPathVars G c :=
  Sum.elim globalPathVariable (fun _ => .inr (.inr j))

/-- Slot circuits assembled directly from path witnesses: a Boolean cycle per
input and a masked, three-telescope clause circuit per clause slot. -/
def concretePathSlotCircuits {n c m : ℕ}
    (representative : Fin n → Fin n × Node)
    (kind : Fin m → Fin n ⊕ Fin c)
    (booleanPath : ∀ i, Path (Fin n × Node) (representative i) (representative i))
    (old clone : Fin c → Fin 3 → Fin n × Node)
    (active sign : Fin c → Fin 3 → Bool)
    (forward : ∀ j i, Path (Fin n × Node) (old j i) (clone j i))
    (backward : ∀ j i, Path (Fin n × Node) (clone j i) (old j i)) :
    Fin m → F₂Circuit (GlobalPathVars (Fin n × Node) c) :=
  Sum.elim
    (fun i => booleanSlotCircuit globalPathVariable (booleanPath i))
      (fun j => maskedClausePathsCircuit (globalClauseVariable j)
      (old j) (clone j) (active j) (sign j)
      (forward j) (backward j)) ∘ kind

/-- Construct the actual double-tree paths from the counted leaf-to-leaf walks,
then compile each old generator slot directly to its shared target circuit. -/
noncomputable def automaticPathSlotCircuits {n c m : ℕ}
    (depth : Fin n → ℕ) (representative : Fin n → List Bool)
    (kind : Fin m → Fin n ⊕ Fin c)
    (vars : Fin c → Fin 3 → Fin n)
    (clone : Fin c → Fin 3 → List Bool)
    (active sign : Fin c → Fin 3 → Bool)
    (hrep : ∀ i, (representative i).length = depth i)
    (hclone : ∀ j i, (clone j i).length = depth (vars j i))
    (hdepth : ∀ i, 0 < depth i) :
    Fin m → F₂Circuit (GlobalPathVars (Fin n × Node) c) :=
  let repNode : Fin n → Fin n × Node := fun i => (i, .leaf (representative i))
  let booleanPath : ∀ i, Path (Fin n × Node) (repNode i) (repNode i) :=
    fun i => P06TwoTreeCombined.mapPath (fun v => (i, v))
      (balancedLeafPath (depth i) (representative i) (representative i)
        (hrep i) (hrep i) (hdepth i))
  let oldNode : Fin c → Fin 3 → Fin n × Node := fun j i =>
    (vars j i, .leaf (representative (vars j i)))
  let cloneNode : Fin c → Fin 3 → Fin n × Node := fun j i =>
    (vars j i, .leaf (clone j i))
  let forward : ∀ j i, Path (Fin n × Node) (oldNode j i) (cloneNode j i) :=
    fun j i => P06TwoTreeCombined.mapPath (fun v => (vars j i, v))
      (balancedLeafPath (depth (vars j i)) (representative (vars j i)) (clone j i)
        (hrep (vars j i)) (hclone j i) (hdepth (vars j i)))
  let backward : ∀ j i, Path (Fin n × Node) (cloneNode j i) (oldNode j i) :=
    fun j i => P06TwoTreeCombined.mapPath (fun v => (vars j i, v))
      (balancedLeafPath (depth (vars j i)) (clone j i) (representative (vars j i))
        (hclone j i) (hrep (vars j i)) (hdepth (vars j i)))
  concretePathSlotCircuits repNode kind booleanPath oldNode cloneNode active sign
    forward backward

def pathReplacementFamily {n c m : ℕ}
    (representative : Fin n → Fin n × Node)
    (slots : Fin m → F₂Circuit (GlobalPathVars (Fin n × Node) c)) :
    Fin n ⊕ Fin m → F₂Circuit (GlobalPathVars (Fin n × Node) c) :=
  Sum.elim (fun i => inputCircuit (.inl (representative i))) slots

def executablePathSlots {n c m : ℕ} (kind : Fin m → Fin n ⊕ Fin c)
    (vars : Fin c → Fin 3 → Fin n) (active sign : Fin c → Fin 3 → Bool)
    (depth : Fin n → ℕ) (rep : Fin n → List Bool)
    (clone : Fin c → Fin 3 → List Bool)
    (hrep : ∀ i, (rep i).length = depth i)
    (hclone : ∀ j i, (clone j i).length = depth (vars j i))
    (hdepth : ∀ i, 0 < depth i) :
    Fin m → F₂Circuit (GlobalPathVars (Fin n × Node) c) :=
  automaticPathSlotCircuits depth rep kind vars clone active sign hrep hclone hdepth

def BidirectionalIPS : Prop :=
  ∀ {n c m : ℕ}
    (kind : Fin m → Fin n ⊕ Fin c) (vars : Fin c → Fin 3 → Fin n)
    (active sign : Fin c → Fin 3 → Bool)
    (certificate : MvPolynomial (Fin n ⊕ Fin m) (ZMod 2))
    (source : F₂Circuit (Fin n ⊕ Fin m))
    (hsource : polynomialValue source = certificate)
    (hzero : MvPolynomial.aeval P06CertificateComposition.zeroValues certificate = 0)
    (hone : MvPolynomial.aeval
      (P06CertificateComposition.generatorValues
        (P06MaskedFullCertificate.maskedOldGenerator kind vars active sign))
      certificate = 1),
    let allocation := P06ExecutableActiveAllocation.executable_allocation_spec vars active
    let depth := P06ExecutableActiveAllocation.executableDepth vars active
    let rep := P06ExecutableActiveAllocation.executableRepresentative vars active
    let clone := P06ExecutableActiveAllocation.executableClone vars active
    let hrep := fun i => (allocation.2.1 i).2.1
    let hclone := allocation.2.2.1
    let hdepth := fun i => (allocation.2.1 i).1
    let slots := executablePathSlots kind vars active sign depth rep clone hrep hclone hdepth
    let output := substituteSumFamily
      (pathReplacementFamily (fun i => (i, .leaf (rep i))) slots) source
    MvPolynomial.aeval P06CertificateComposition.zeroValues (polynomialValue output) = 0 ∧
    MvPolynomial.aeval
      (P06GlobalSlots.globalValues
        (P06MaskedFullCertificate.maskedCloneGenerator vars clone active sign))
      (polynomialValue output) = 1 ∧
    (polynomialValue output).totalDegree ≤ certificate.totalDegree +
      P06CNFPullback.sourceYDegree certificate *
        (Nat.clog 2 (2 * P06OccurrenceBound.maxDepth depth + 1) + 2) ∧
    output.size ≤ source.size + n + m *
      (96 * P06OccurrenceBound.maxDepth depth + 79) ∧
    P06GlobalSlots.Allowed (P06TwoTreeCombined.groupedEdge depth)
      (polynomialValue output) ∧
    P06FiniteSupport.GlobalFiniteNodes depth (polynomialValue output) ∧
    (∑ g : Fin n, ((nodes (depth g)).length + 2)) ≤
      6 * (n + P06ActiveAllocation.activeLiteralCount active) ∧
    (∑ g : Fin n, (possibleEdges (depth g)).length) ≤
      18 * (n + P06ActiveAllocation.activeLiteralCount active) ∧
    Function.Injective (fun p : P06ActiveAllocation.ActiveLiteralPosition active =>
      P06ActiveAllocation.activeOccurrenceVertex vars clone p.1) ∧
    (∀ v : P06ActiveAllocation.Var n,
      (incidentSlots (depth v.1) v.2).length +
        (P06ActiveAllocation.activeClauseOccurrences vars clone active v).card ≤ 3) ∧
    MvPolynomial.aeval (P06TwoTreeReverse.oldZero (n := n) (c := c))
      (P06TwoTreeReverse.reverseCertificate (polynomialValue output)) = 0 ∧
    MvPolynomial.aeval (P06MaskedReverse.oldValues vars active sign)
      (P06TwoTreeReverse.reverseCertificate (polynomialValue output)) = 1 ∧
    (P06TwoTreeReverse.reverseCertificate (polynomialValue output)).totalDegree ≤
      (polynomialValue output).totalDegree
end
end P06TwoTreeCircuit

end


