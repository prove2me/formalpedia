-- Prove2me | Definitions.hex_a4.hex_95.Def_P06CNFPullbackAtomic
-- name    : P06CNFPullbackAtomic
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T07:10:30.552544+00:00
-- url     : https://prove2.me/theorems/a4951b71-0fbf-5fb7-8c10-2d785f6abe6c
-- title:
--   Atomic arithmetic DAGs and the bounded-width CNF pullback over F₂
-- statement:
--   Ordered arithmetic programs, original and extended IPS generators, valid local slots, explicit auxiliary expressions, the indexed atomic compiler and shared replacement DAG, with the degree factor and gate budget.
-- source:
--   P06 CNF re-encoding result P06CNFPullback.constructed_cnf_pullback_size, from PullbackSize.lean and its local declaration dependencies. The proof concerns this bounded-width pullback only.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Tactic.Ring

namespace BooleanLift

open scoped BigOperators

open MvPolynomial

abbrev K := ZMod 2
abbrev Vars (n : ℕ) := Fin n

abbrev Poly (α : Type*) := MvPolynomial α K

variable {n : ℕ}

noncomputable section

/-- The Boolean generators `xᵢ² + xᵢ`. -/
def booleanGenerator (i : Vars n) : Poly (Vars n) := X i ^ 2 + X i

end
end BooleanLift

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

end FiniteDAG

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

end P06TwoTreeCircuit

namespace P06CNFPullback

abbrev K := ZMod 2
abbrev Poly (α : Type*) := MvPolynomial α K

noncomputable section

/-- A syntactic literal is represented by its falsifying polynomial factor:
`x` or `1+x`, according to its sign. -/
abbrev Literal (n : ℕ) := Fin n × Bool

def literalFactor {n : ℕ} {α : Type*} (x : Fin n → Poly α)
    (l : Literal n) : Poly α :=
  if l.2 then 1 + x l.1 else x l.1

/-- A square-free signed literal product. -/
def literalProduct {n : ℕ} (x : Fin n → Poly (Fin n))
    (term : List (Literal n)) : Poly (Fin n) :=
  (term.map (literalFactor x)).prod

/-- An XOR of signed literal products, represented by its explicit summand list. -/
def xorProductSum {n : ℕ} (terms : List (List (Literal n))) : Poly (Fin n) :=
  (terms.map (literalProduct (fun i => MvPolynomial.X i))).sum

/-- Explicit bounded-XOR-product-sum auxiliary expressions. -/
structure AuxiliaryExpressions (n m s : ℕ) where
  terms : Fin m → List (List (Literal n))
  termBound : ∀ j, (terms j).length ≤ s
  squareFree : ∀ j, ∀ term ∈ terms j, term.Nodup

def auxiliaryPolynomial {n m s : ℕ} (Q : AuxiliaryExpressions n m s)
    (j : Fin m) : Poly (Fin n) :=
  xorProductSum (Q.terms j)

/-- Specialize a recompiled clause by replacing each auxiliary variable with its
explicit XOR-product-sum expression. -/
def specializedLiteral {n m s : ℕ} (Q : AuxiliaryExpressions n m s)
    (l : Sum (Fin n) (Fin m) × Bool) : Poly (Fin n) :=
  let atom := Sum.elim (MvPolynomial.X ·) (auxiliaryPolynomial Q) l.1
  if l.2 then 1 + atom else atom

def specializedClausePolynomial {n m s : ℕ} (Q : AuxiliaryExpressions n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) : Poly (Fin n) :=
  (clause.map (specializedLiteral Q)).prod

def originalClausePolynomial {n : ℕ} (clause : List (Literal n)) : Poly (Fin n) :=
  (clause.map (literalFactor (fun i => MvPolynomial.X i))).prod

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section

/-- Input auxiliary sums with square-freeness on the underlying variable
projection, so opposite signs of one variable cannot both occur. -/
structure AuxiliaryExpressionData (n m s : ℕ) where
  terms : Fin m → List (List (Literal n))
  termBound : ∀ j, (terms j).length ≤ s
  squareFreeByVariable : ∀ j, ∀ term ∈ terms j,
    (term.map fun lit => lit.1).Nodup

private theorem nodup_literals_of_nodup_variable_projection {n : ℕ}
    (term : List (Literal n))
    (hproj : (term.map fun lit => lit.1).Nodup) : term.Nodup := by
  induction term with
  | nil => simp
  | cons lit rest ih =>
      have hcons : lit.1 ∉ rest.map (fun item => item.1) ∧
          (rest.map fun item => item.1).Nodup := by
        simpa using hproj
      apply List.nodup_cons.mpr
      constructor
      · intro hmem
        exact hcons.1 (List.mem_map.mpr ⟨lit, hmem, rfl⟩)
      · exact ih hcons.2

/-- Convert the stronger input record to the legacy clause-expression API. -/
def AuxiliaryExpressionData.toLegacy {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) : AuxiliaryExpressions n m s where
  terms := Q.terms
  termBound := Q.termBound
  squareFree := by
    intro j term hterm
    exact nodup_literals_of_nodup_variable_projection term
      (Q.squareFreeByVariable j term hterm)

def sqfSpecializedClausePolynomial {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) : Poly (Fin n) :=
  specializedClausePolynomial Q.toLegacy clause

def coordinateEmbedding {n : ℕ} (i : Fin n) :
    Poly (Fin 1) →+* Poly (Fin n) :=
  (MvPolynomial.aeval (fun _ : Fin 1 => MvPolynomial.X i)).toRingHom

def positiveLiteralCount {n : ℕ} (term : List (Literal n)) (i : Fin n) : ℕ :=
  (term.filter fun lit => decide (lit.1 = i ∧ lit.2 = false)).length

def negativeLiteralCount {n : ℕ} (term : List (Literal n)) (i : Fin n) : ℕ :=
  (term.filter fun lit => decide (lit.1 = i ∧ lit.2 = true)).length

/-- Expansion choices for auxiliary literals only. Ordinary literal factors
are deterministic; a negated auxiliary adds the constant summand. -/
def auxiliaryExpansionChoices {n m s : ℕ} (Q : AuxiliaryExpressionData n m s) :
    List (Sum (Fin n) (Fin m) × Bool) → List ℕ
  | [] => []
  | (atom, negated) :: rest =>
      match atom with
      | Sum.inl _ => auxiliaryExpansionChoices Q rest
      | Sum.inr j =>
          ((Q.terms j).length + (if negated then 1 else 0)) ::
            auxiliaryExpansionChoices Q rest

/-- Number of auxiliary literal occurrences, counting repeated references. -/
def auxiliaryWidth {n m s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) : ℕ :=
  (auxiliaryExpansionChoices Q clause).length

/-- Degree multiplier asserted for the bounded-width CNF pullback. -/
def cnfPullbackDegreeFactor (n w : ℕ) : ℕ :=
  max 1 (max ((w + 1) * n) (2 * n))

def cartesianLiteralTerms {n : ℕ} :
    List (List (List (Literal n))) → List (List (Literal n))
  | [] => [[]]
  | choices :: rest =>
      choices.flatMap fun term =>
        (cartesianLiteralTerms rest).map (fun tail => term ++ tail)

/-- Syntactic literal-list summands underlying the expansion choices. The empty
list represents the constant product one in the negated-auxiliary case. -/
def literalExpansionLiteralTerms {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (lit : Sum (Fin n) (Fin m) × Bool) : List (List (Literal n)) :=
  match lit.1 with
  | Sum.inl i => [[(i, lit.2)]]
  | Sum.inr j => if lit.2 then [] :: Q.terms j else Q.terms j

/-- The explicit expanded clause summands are literal-list products, not merely
opaque polynomial summands. -/
def expandedClauseLiteralTerms {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s)
    (clause : List (Sum (Fin n) (Fin m) × Bool)) : List (List (Literal n)) :=
  cartesianLiteralTerms (clause.map (literalExpansionLiteralTerms Q))

def ordinaryClauseVariables {n m : ℕ}
    (clause : List (Sum (Fin n) (Fin m) × Bool)) : List (Fin n) :=
  clause.filterMap fun lit =>
    match lit.1 with
    | Sum.inl i => some i
    | Sum.inr _ => none

/-- Expand `Q^2 + Q` as `Q * (1 + Q)`, retaining at most `s²+s`
signed-literal product terms. -/
def auxiliaryBooleanSlotLiteralTerms {n m s : ℕ}
    (Q : AuxiliaryExpressionData n m s) (j : Fin m) : List (List (Literal n)) :=
  ((Q.terms j).flatMap fun left =>
    (Q.terms j).map fun right => left ++ right) ++ Q.terms j

/-- A polynomial arithmetic-circuit AST. `input` stores a coefficient or
variable leaf in the ambient polynomial ring; `add` and `mul` are arithmetic
gates. Explicit local factor compilers below use only `0`, `1`, `X`, and
`1 + X` as leaves, not arbitrary precomputed coordinate polynomials. -/
inductive LocalFactorCircuit (α : Type*) where
  | input : Poly α → LocalFactorCircuit α
  | add : LocalFactorCircuit α → LocalFactorCircuit α → LocalFactorCircuit α
  | mul : LocalFactorCircuit α → LocalFactorCircuit α → LocalFactorCircuit α

/-- Powers are compiled by repeated multiplication; no polynomial-valued input
is used except the single variable/base circuit. -/
def polynomialPowerCircuit {α : Type*}
    (base : LocalFactorCircuit α) : ℕ → LocalFactorCircuit α
  | 0 => .input 1
  | k + 1 => .mul base (polynomialPowerCircuit base k)

def coordinateFactorCircuitOne (u v : ℕ) :
    LocalFactorCircuit (Fin 1) :=
  .mul
    (polynomialPowerCircuit (.input (MvPolynomial.X (0 : Fin 1))) u)
    (polynomialPowerCircuit
      (.add (.input 1) (.input (MvPolynomial.X (0 : Fin 1))) ) v)

def coordinateReductionCircuitOne (u v : ℕ) :
    LocalFactorCircuit (Fin 1) :=
  if u = 0 then
    polynomialPowerCircuit
      (.add (.input 1) (.input (MvPolynomial.X (0 : Fin 1))))
      (if v = 0 then 0 else 1)
  else if v = 0 then .input (MvPolynomial.X (0 : Fin 1)) else .input 0

/-- Compile the finite geometric quotient using its defining addition and
power recurrence. -/
def geometricQuotientCircuitOne (base : LocalFactorCircuit (Fin 1)) :
    ℕ → LocalFactorCircuit (Fin 1)
  | 0 => .input 0
  | 1 => .input 0
  | k + 2 =>
      .add (geometricQuotientCircuitOne base (k + 1))
        (polynomialPowerCircuit base k)

def coordinateQuotientCircuitOne (u v : ℕ) :
    LocalFactorCircuit (Fin 1) :=
  if u = 0 then
    if v ≤ 1 then .input 0
    else geometricQuotientCircuitOne
      (.add (.input 1) (.input (MvPolynomial.X (0 : Fin 1)))) v
  else if v = 0 then
    if u ≤ 1 then .input 0
    else geometricQuotientCircuitOne
      (.input (MvPolynomial.X (0 : Fin 1))) u
  else
    .mul
      (polynomialPowerCircuit
        (.input (MvPolynomial.X (0 : Fin 1))) (u - 1))
      (polynomialPowerCircuit
        (.add (.input 1) (.input (MvPolynomial.X (0 : Fin 1)))) (v - 1))

def LocalFactorCircuit.mapInputs {α β : Type*} :
    (Poly α →+* Poly β) → LocalFactorCircuit α → LocalFactorCircuit β
  | φ, .input p => .input (φ p)
  | φ, .add p q => .add (mapInputs φ p) (mapInputs φ q)
  | φ, .mul p q => .mul (mapInputs φ p) (mapInputs φ q)

def coordinateFactorCircuitAt {n : ℕ} (i : Fin n) (u v : ℕ) :
    LocalFactorCircuit (Fin n) :=
  LocalFactorCircuit.mapInputs (coordinateEmbedding i)
    (coordinateFactorCircuitOne u v)

def coordinateReductionCircuitAt {n : ℕ} (i : Fin n) (u v : ℕ) :
    LocalFactorCircuit (Fin n) :=
  LocalFactorCircuit.mapInputs (coordinateEmbedding i)
    (coordinateReductionCircuitOne u v)

def coordinateQuotientCircuitAt {n : ℕ} (i : Fin n) (u v : ℕ) :
    LocalFactorCircuit (Fin n) :=
  LocalFactorCircuit.mapInputs (coordinateEmbedding i)
    (coordinateQuotientCircuitOne u v)

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section
open MvPolynomial

abbrev OriginalSource (n k : ℕ) := Sum (Fin n) (Fin k)
abbrev ExtendedVariables (n m : ℕ) := Sum (Fin n) (Fin m)
abbrev ExtendedSource (n m q : ℕ) := Sum (ExtendedVariables n m) (Fin q)

def originalZeroMap {n k : ℕ} : OriginalSource n k → Poly (Fin n) :=
  Sum.elim X (fun _ => 0)

def originalFilledMap {n k : ℕ} (generators : Fin k → Poly (Fin n)) :
    OriginalSource n k → Poly (Fin n) :=
  Sum.elim X generators

def extendedZeroMap {n m q : ℕ} :
    ExtendedSource n m q → Poly (ExtendedVariables n m) :=
  Sum.elim X (fun _ => 0)

def extendedFilledMap {n m q : ℕ}
    (generators : Fin q → Poly (ExtendedVariables n m)) :
    ExtendedSource n m q → Poly (ExtendedVariables n m) :=
  Sum.elim X generators

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section
open MvPolynomial

inductive LocalSlot (n m c : ℕ) where
  | originalBoolean : Fin n → LocalSlot n m c
  | auxiliaryBoolean : Fin m → LocalSlot n m c
  | definition : List (ExtendedVariables n m × Bool) → LocalSlot n m c
  | replacement : List (ExtendedVariables n m × Bool) → Fin c → LocalSlot n m c

def booleanSlotIndex {n c : ℕ} (i : Fin n) : Fin (n + c) :=
  finSumFinEquiv (Sum.inl i)

def clauseSlotIndex {n c : ℕ} (j : Fin c) : Fin (n + c) :=
  finSumFinEquiv (Sum.inr j)

def cnfOriginalGenerators {n c : ℕ} (old : Fin c → List (Literal n)) :
    Fin (n + c) → Poly (Fin n) :=
  fun i => Sum.elim BooleanLift.booleanGenerator
    (fun j => originalClausePolynomial (old j)) (finSumFinEquiv.symm i)

def rawClausePolynomial {n m : ℕ}
    (clause : List (ExtendedVariables n m × Bool)) : Poly (ExtendedVariables n m) :=
  (clause.map fun lit => if lit.2 then 1 + X lit.1 else X lit.1).prod

def extendedSlotGenerator {n m c : ℕ} : LocalSlot n m c → Poly (ExtendedVariables n m)
  | .originalBoolean i => X (Sum.inl i) ^ 2 + X (Sum.inl i)
  | .auxiliaryBoolean j => X (Sum.inr j) ^ 2 + X (Sum.inr j)
  | .definition clause => rawClausePolynomial clause
  | .replacement clause _ => rawClausePolynomial clause

/-- The assumptions mirror the original fixed-width CNF re-encoding claim:
every definition vanishes and every replacement agrees on the Boolean cube;
ordinary clauses and original clauses are normalized by variable. -/
structure ValidLocalSlots {n m c q s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (old : Fin c → List (Literal n)) (w : ℕ) (slot : Fin q → LocalSlot n m c) : Prop where
  originalNodup : ∀ j, ((old j).map fun lit => lit.1).Nodup
  clauseNodup : ∀ j clause,
    (slot j = .definition clause ∨ ∃ k, slot j = .replacement clause k) →
      (ordinaryClauseVariables clause).Nodup
  width : ∀ j clause,
    (slot j = .definition clause ∨ ∃ k, slot j = .replacement clause k) →
      auxiliaryWidth Q clause ≤ w
  definitionSound : ∀ j clause, slot j = .definition clause →
    ∀ a : Fin n → K, aeval a (sqfSpecializedClausePolynomial Q clause) = 0
  replacementSound : ∀ j clause k, slot j = .replacement clause k →
    ∀ a : Fin n → K,
      aeval a (sqfSpecializedClausePolynomial Q clause + originalClausePolynomial (old k)) = 0

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section
open MvPolynomial P06TwoTreeCircuit

def finiteReplacementBank {σ τ : Type} [Fintype σ] (images : σ → FiniteDAG τ K) :
    PackedFamily τ K (Fintype.card σ) :=
  packFamily (Fintype.card σ) (fun i => images ((Fintype.equivFin σ).symm i))

def pullbackSharedDAG {σ τ : Type} [Fintype σ]
    (images : σ → FiniteDAG τ K) (source : FiniteDAG σ K) : FiniteDAG τ K :=
  let bank := finiteReplacementBank images
  ⟨bank.size + source.size,
    OrderedProgram.substituteProgram bank.nodes
      (fun z => bank.output (Fintype.equivFin σ z)) source.nodes,
    Fin.natAdd bank.size source.output⟩

end
end P06CNFPullback

namespace P06CNFPullback

noncomputable section
open MvPolynomial P06TwoTreeCircuit

inductive AtomicLocalCircuit {α : Type} : LocalFactorCircuit α → Type where
  | zero : AtomicLocalCircuit (.input 0)
  | one : AtomicLocalCircuit (.input 1)
  | var (i : α) : AtomicLocalCircuit (.input (X i))
  | add {p q} : AtomicLocalCircuit p → AtomicLocalCircuit q → AtomicLocalCircuit (.add p q)
  | mul {p q} : AtomicLocalCircuit p → AtomicLocalCircuit q → AtomicLocalCircuit (.mul p q)

def AtomicLocalCircuit.toDAG {α : Type} {p : LocalFactorCircuit α} :
    AtomicLocalCircuit p → FiniteDAG α K
  | .zero => ⟨1, .snoc .nil (.constant 0), Fin.last 0⟩
  | .one => ⟨1, .snoc .nil (.constant 1), Fin.last 0⟩
  | .var i => ⟨1, .snoc .nil (.input i), Fin.last 0⟩
  | .add hp hq =>
      let p := hp.toDAG
      let q := hq.toDAG
      ⟨p.size + q.size + 1,
        .snoc (OrderedProgram.append p.nodes q.nodes)
          (.add (Fin.castAdd q.size p.output) (Fin.natAdd p.size q.output)),
        Fin.last (p.size + q.size)⟩
  | .mul hp hq =>
      let p := hp.toDAG
      let q := hq.toDAG
      ⟨p.size + q.size + 1,
        .snoc (OrderedProgram.append p.nodes q.nodes)
          (.mul (Fin.castAdd q.size p.output) (Fin.natAdd p.size q.output)),
        Fin.last (p.size + q.size)⟩

/-- Renaming source variables preserves the explicit atomic-leaf witness. -/
def AtomicLocalCircuit.rename {α β : Type} (f : α → β)
    {p : LocalFactorCircuit α} : AtomicLocalCircuit p →
      AtomicLocalCircuit (LocalFactorCircuit.mapInputs (MvPolynomial.rename f).toRingHom p)
  | .zero => by simpa [LocalFactorCircuit.mapInputs] using (AtomicLocalCircuit.zero (α := β))
  | .one => by simpa [LocalFactorCircuit.mapInputs] using (AtomicLocalCircuit.one (α := β))
  | .var i => by simpa [LocalFactorCircuit.mapInputs] using (AtomicLocalCircuit.var (f i))
  | .add hp hq => by simpa [LocalFactorCircuit.mapInputs] using
      (AtomicLocalCircuit.add (hp.rename f) (hq.rename f))
  | .mul hp hq => by simpa [LocalFactorCircuit.mapInputs] using
      (AtomicLocalCircuit.mul (hp.rename f) (hq.rename f))

def atomicPower {α : Type} (base : LocalFactorCircuit α)
    (hbase : AtomicLocalCircuit base) : (k : ℕ) →
      AtomicLocalCircuit (polynomialPowerCircuit base k)
  | 0 => .one
  | k + 1 => .mul hbase (atomicPower base hbase k)

def atomicGeometricQuotient (base : LocalFactorCircuit (Fin 1))
    (hbase : AtomicLocalCircuit base) (k : ℕ) :
    AtomicLocalCircuit (geometricQuotientCircuitOne base k) :=
  match k with
  | 0 => .zero
  | 1 => .zero
  | k + 2 => .add (atomicGeometricQuotient base hbase (k + 1))
      (atomicPower base hbase k)
termination_by k

def atomicCoordinateFactorOne (u v : ℕ) :
    AtomicLocalCircuit (coordinateFactorCircuitOne u v) := by
  exact .mul (atomicPower _ (.var (0 : Fin 1)) u)
    (atomicPower _ (.add .one (.var (0 : Fin 1))) v)

def atomicCoordinateReductionOne (u v : ℕ) :
    AtomicLocalCircuit (coordinateReductionCircuitOne u v) := by
  by_cases hu : u = 0
  · rw [coordinateReductionCircuitOne, if_pos hu]
    exact atomicPower _ (.add .one (.var (0 : Fin 1))) _
  · by_cases hv : v = 0
    · rw [coordinateReductionCircuitOne, if_neg hu, if_pos hv]
      exact .var (0 : Fin 1)
    · rw [coordinateReductionCircuitOne, if_neg hu, if_neg hv]
      exact .zero

def atomicCoordinateQuotientOne (u v : ℕ) :
    AtomicLocalCircuit (coordinateQuotientCircuitOne u v) := by
  unfold coordinateQuotientCircuitOne
  split_ifs
  · exact .zero
  · exact atomicGeometricQuotient _ (.add .one (.var (0 : Fin 1))) _
  · exact .zero
  · exact atomicGeometricQuotient _ (.var (0 : Fin 1)) _
  · exact .mul (atomicPower _ (.var (0 : Fin 1)) _)
      (atomicPower _ (.add .one (.var (0 : Fin 1))) _)

theorem coordinateEmbedding_eq_rename {n : ℕ} (i : Fin n) :
    coordinateEmbedding i = (MvPolynomial.rename (fun _ : Fin 1 => i)).toRingHom := by
  apply RingHom.ext
  intro p
  change aeval (fun _ : Fin 1 => X i) p =
    rename (fun _ : Fin 1 => i) p
  rw [MvPolynomial.rename_eq_aeval]
  rfl

def atomicCoordinateFactor {n : ℕ} (i : Fin n) (u v : ℕ) :
    AtomicLocalCircuit (coordinateFactorCircuitAt i u v) := by
  rw [coordinateFactorCircuitAt, coordinateEmbedding_eq_rename]
  exact (atomicCoordinateFactorOne u v).rename (fun _ => i)

def atomicCoordinateReduction {n : ℕ} (i : Fin n) (u v : ℕ) :
    AtomicLocalCircuit (coordinateReductionCircuitAt i u v) := by
  rw [coordinateReductionCircuitAt, coordinateEmbedding_eq_rename]
  exact (atomicCoordinateReductionOne u v).rename (fun _ => i)

def atomicCoordinateQuotient {n : ℕ} (i : Fin n) (u v : ℕ) :
    AtomicLocalCircuit (coordinateQuotientCircuitAt i u v) := by
  rw [coordinateQuotientCircuitAt, coordinateEmbedding_eq_rename]
  exact (atomicCoordinateQuotientOne u v).rename (fun _ => i)

end
end P06CNFPullback

namespace P06CNFPullback
noncomputable section
open MvPolynomial P06TwoTreeCircuit

def termFactorGate {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    LocalFactorCircuit (Sum (Fin n) (Fin n)) :=
  (coordinateFactorCircuitAt i (positiveLiteralCount term i) (negativeLiteralCount term i)).mapInputs
    (MvPolynomial.rename (Sum.inl : Fin n → Sum (Fin n) (Fin n))).toRingHom

def termReductionGate {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    LocalFactorCircuit (Sum (Fin n) (Fin n)) :=
  (coordinateReductionCircuitAt i (positiveLiteralCount term i) (negativeLiteralCount term i)).mapInputs
    (MvPolynomial.rename (Sum.inl : Fin n → Sum (Fin n) (Fin n))).toRingHom

def termQuotientGate {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    LocalFactorCircuit (Sum (Fin n) (Fin n)) :=
  (coordinateQuotientCircuitAt i (positiveLiteralCount term i) (negativeLiteralCount term i)).mapInputs
    (MvPolynomial.rename (Sum.inl : Fin n → Sum (Fin n) (Fin n))).toRingHom

def atomicTermFactor {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    AtomicLocalCircuit (termFactorGate term i) :=
  (atomicCoordinateFactor i (positiveLiteralCount term i) (negativeLiteralCount term i)).rename Sum.inl

def atomicTermReduction {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    AtomicLocalCircuit (termReductionGate term i) :=
  (atomicCoordinateReduction i (positiveLiteralCount term i) (negativeLiteralCount term i)).rename Sum.inl

def atomicTermQuotient {n : ℕ} (term : List (Literal n)) (i : Fin n) :
    AtomicLocalCircuit (termQuotientGate term i) :=
  (atomicCoordinateQuotient i (positiveLiteralCount term i) (negativeLiteralCount term i)).rename Sum.inl

def explicitTermReduction {n : ℕ} (term : List (Literal n)) :
    List (Fin n) → LocalFactorCircuit (Sum (Fin n) (Fin n))
  | [] => .input 1
  | i :: rest => .mul (termReductionGate term i) (explicitTermReduction term rest)

def explicitTermRepair {n : ℕ} (term : List (Literal n)) :
    List (Fin n) → LocalFactorCircuit (Sum (Fin n) (Fin n))
  | [] => .input 0
  | i :: rest =>
      .add (.mul (.mul (.input (X (Sum.inr i))) (termQuotientGate term i))
          (explicitTermReduction term rest))
        (.mul (termFactorGate term i) (explicitTermRepair term rest))

def atomicExplicitTermReduction {n : ℕ} (term : List (Literal n)) :
    (indices : List (Fin n)) → AtomicLocalCircuit (explicitTermReduction term indices)
  | [] => .one
  | i :: rest => .mul (atomicTermReduction term i) (atomicExplicitTermReduction term rest)

def atomicExplicitTermRepair {n : ℕ} (term : List (Literal n)) :
    (indices : List (Fin n)) → AtomicLocalCircuit (explicitTermRepair term indices)
  | [] => .zero
  | i :: rest => .add
      (.mul (.mul (.var (Sum.inr i)) (atomicTermQuotient term i))
        (atomicExplicitTermReduction term rest))
      (.mul (atomicTermFactor term i) (atomicExplicitTermRepair term rest))

def termRepairGateBudget (n length : ℕ) : ℕ :=
  10 + 10 * length + 16 * length ^ 2 + 6 * n

def explicitRepairSum {n : ℕ} :
    List (List (Literal n)) → LocalFactorCircuit (Sum (Fin n) (Fin n))
  | [] => .input 0
  | term :: rest => .add (explicitTermRepair term Finset.univ.toList)
      (explicitRepairSum rest)

def atomicExplicitRepairSum {n : ℕ} :
    (terms : List (List (Literal n))) → AtomicLocalCircuit (explicitRepairSum terms)
  | [] => .zero
  | term :: rest => .add (atomicExplicitTermRepair term Finset.univ.toList)
      (atomicExplicitRepairSum rest)

end
end P06CNFPullback

namespace P06CNFPullback
noncomputable section
open MvPolynomial P06TwoTreeCircuit

def explicitLiteralGate {n : ℕ} (lit : Literal n) : LocalFactorCircuit (Fin n) :=
  if lit.2 then .add (.input 1) (.input (X lit.1)) else .input (X lit.1)

def atomicLiteralGate {n : ℕ} (lit : Literal n) : AtomicLocalCircuit (explicitLiteralGate lit) := by
  unfold explicitLiteralGate
  split_ifs
  · exact .add .one (.var _)
  · exact .var _

def explicitProductGate {n : ℕ} : List (Literal n) → LocalFactorCircuit (Fin n)
  | [] => .input 1
  | lit :: rest => .mul (explicitLiteralGate lit) (explicitProductGate rest)

def atomicProductGate {n : ℕ} :
    (term : List (Literal n)) → AtomicLocalCircuit (explicitProductGate term)
  | [] => .one
  | lit :: rest => .mul (atomicLiteralGate lit) (atomicProductGate rest)

def explicitAuxiliaryGate {n : ℕ} : List (List (Literal n)) → LocalFactorCircuit (Fin n)
  | [] => .input 0
  | term :: rest => .add (explicitProductGate term) (explicitAuxiliaryGate rest)

def atomicAuxiliaryGate {n : ℕ} :
    (terms : List (List (Literal n))) → AtomicLocalCircuit (explicitAuxiliaryGate terms)
  | [] => .zero
  | term :: rest => .add (atomicProductGate term) (atomicAuxiliaryGate rest)

def repairVariableRename {n c : ℕ} : Sum (Fin n) (Fin n) → OriginalSource n (n + c) :=
  Sum.elim Sum.inl (fun i => Sum.inr (booleanSlotIndex i))

def explicitSlotSumGate {n c : ℕ} (terms : List (List (Literal n))) :
    LocalFactorCircuit (OriginalSource n (n + c)) :=
  (explicitRepairSum terms).mapInputs (MvPolynomial.rename (repairVariableRename (c := c))).toRingHom

def atomicSlotSumGate {n c : ℕ} (terms : List (List (Literal n))) :
    AtomicLocalCircuit (explicitSlotSumGate (c := c) terms) :=
  (atomicExplicitRepairSum terms).rename repairVariableRename

def concreteSlotGate {n m c s : ℕ} (Q : AuxiliaryExpressionData n m s) :
    LocalSlot n m c → LocalFactorCircuit (OriginalSource n (n + c))
  | .originalBoolean i => .input (X (Sum.inr (booleanSlotIndex i)))
  | .auxiliaryBoolean j => explicitSlotSumGate (auxiliaryBooleanSlotLiteralTerms Q j)
  | .definition clause => explicitSlotSumGate (expandedClauseLiteralTerms Q clause)
  | .replacement clause j => .add (explicitSlotSumGate (expandedClauseLiteralTerms Q clause))
      (.input (X (Sum.inr (clauseSlotIndex j))))

def atomicConcreteSlotGate {n m c s : ℕ} (Q : AuxiliaryExpressionData n m s) :
    (slot : LocalSlot n m c) → AtomicLocalCircuit (concreteSlotGate Q slot)
  | .originalBoolean _i => .var _
  | .auxiliaryBoolean _j => atomicSlotSumGate _
  | .definition _clause => atomicSlotSumGate _
  | .replacement _clause _j => .add (atomicSlotSumGate _) (.var _)

def pullbackInputGate {n m c q s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (slot : Fin q → LocalSlot n m c) :
    ExtendedSource n m q → LocalFactorCircuit (OriginalSource n (n + c))
  | .inl (.inl i) => .input (X (Sum.inl i))
  | .inl (.inr j) => (explicitAuxiliaryGate (Q.terms j)).mapInputs
      (MvPolynomial.rename (Sum.inl : Fin n → OriginalSource n (n + c))).toRingHom
  | .inr j => concreteSlotGate Q (slot j)

def atomicPullbackInputGate {n m c q s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (slot : Fin q → LocalSlot n m c) :
    (z : ExtendedSource n m q) → AtomicLocalCircuit (pullbackInputGate Q slot z)
  | .inl (.inl _i) => .var _
  | .inl (.inr j) => (atomicAuxiliaryGate (Q.terms j)).rename Sum.inl
  | .inr j => atomicConcreteSlotGate Q (slot j)

def constructedInputDAG {n m c q s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (slot : Fin q → LocalSlot n m c) (z : ExtendedSource n m q) :
    FiniteDAG (OriginalSource n (n + c)) K :=
  (atomicPullbackInputGate Q slot z).toDAG

def constructedPullbackDAG {n m c q s : ℕ} (Q : AuxiliaryExpressionData n m s)
    (slot : Fin q → LocalSlot n m c) (source : FiniteDAG (ExtendedSource n m q) K) :
    FiniteDAG (OriginalSource n (n + c)) K :=
  pullbackSharedDAG (constructedInputDAG Q slot) source

end
end P06CNFPullback

namespace P06CNFPullback

open MvPolynomial P06TwoTreeCircuit

/-- Uniform atomic gate cost of one replacement, polynomial for fixed width. -/
def pullbackInputGateBudget (n s w : ℕ) : ℕ :=
  4 + s * (2 + 4 * n) +
    (s ^ 2 + s) * (2 + n * termRepairGateBudget n (2 * n)) +
    (s + 1) ^ w * (2 + n * termRepairGateBudget n ((w + 1) * n))

end P06CNFPullback


