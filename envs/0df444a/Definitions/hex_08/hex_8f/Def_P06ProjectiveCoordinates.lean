-- Prove2me | Definitions.hex_08.hex_8f.Def_P06ProjectiveCoordinates
-- name    : P06ProjectiveCoordinates
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T07:21:16.350865+00:00
-- url     : https://prove2.me/theorems/088f4566-eb8a-5bee-bc7d-520dc86cd6a4
-- title:
--   Projective subfield norm repair: finite arithmetic DAGs, coordinate compilation and coefficient budgets
-- statement:
--   A finite field tower in characteristic two, ordered arithmetic DAGs, binary word representations, normalized coordinate bases and multiplication tables, adjusted blocks, support-sensitive local bank costs, and the formal slot-linear norm repair predicate with its degree and circuit budgets.
-- source:
--   P06 projective subfield descent for the disjoint norm repair, P06ProjectiveCoordinateRoot.projective_coordinate_root from ProjectiveCoordinateRoot.lean. The result concerns the stated structured input, not arbitrary CNFs.

import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.MvPolynomial.Variables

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

end P06TwoTreeCircuit

namespace P06SubfieldNormCircuit

open P06TwoTreeCircuit Module

/-- A finite basis together with its multiplication table in coordinates. -/
structure CoordinateSystem (K E : Type) [CommSemiring K] [CommSemiring E]
    [Algebra K E] (e : ℕ) where
  basis : Basis (Fin e) K E
  multiplication : Fin e → Fin e → Fin e → K
  multiplication_spec : ∀ i j k,
    basis.repr (basis i * basis j) k = multiplication i j k

namespace CoordinateSystem

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {e : ℕ} (D : CoordinateSystem K E e)

noncomputable def coord (x : E) (i : Fin e) : K := D.basis.repr x i

end CoordinateSystem

/-- A one-node constant DAG. -/
def constantDAG {σ K : Type} [CommSemiring K] (c : K) : FiniteDAG σ K :=
  ⟨1, .snoc .nil (.constant c), Fin.last 0⟩

/-- A one-node input DAG. -/
def inputDAG {σ K : Type} [CommSemiring K] (x : σ) : FiniteDAG σ K :=
  ⟨1, .snoc .nil (.input x), Fin.last 0⟩

def addDAG {σ K : Type} [CommSemiring K]
    (p q : FiniteDAG σ K) : FiniteDAG σ K :=
  ⟨p.size + q.size + 1,
    .snoc (.append p.nodes q.nodes)
      (.add (Fin.castAdd q.size p.output) (Fin.natAdd p.size q.output)),
    Fin.last (p.size + q.size)⟩

def coordinatePairFinset (e : ℕ) : Finset (Fin e × Fin e) :=
  Finset.univ ×ˢ Finset.univ

noncomputable def coordinatePairList (e : ℕ) : List (Fin e × Fin e) :=
  (coordinatePairFinset e).toList

/-- A local multiplication-table term circuit. Its five nodes read two
coordinates, multiply them, load a table coefficient, and scale the product. -/
def multiplicationTermDAG {K : Type} [CommSemiring K] {e : ℕ}
    (a b : Fin e) (c : K) : FiniteDAG (Fin e ⊕ Fin e) K :=
  ⟨5,
    .snoc
      (.snoc
        (.snoc
          (.snoc
            (.snoc .nil (.input (.inl a)))
            (.input (.inr b)))
          (.mul (Fin.castSucc (Fin.last 0)) (Fin.last 1)))
        (.constant c))
      (.mul (Fin.castSucc (Fin.last 2)) (Fin.last 3)),
    Fin.last 4⟩

def multiplicationCoordinateDAG {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) (c : Fin e) :
    List (Fin e × Fin e) → FiniteDAG (Fin e ⊕ Fin e) K
  | [] => constantDAG 0
  | (a, b) :: ps =>
      addDAG (multiplicationTermDAG a b (D.multiplication a b c))
        (multiplicationCoordinateDAG D c ps)

noncomputable def multiplicationCoordinateFamily {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) :
    Fin e → FiniteDAG (Fin e ⊕ Fin e) K :=
  fun c => multiplicationCoordinateDAG D c (coordinatePairList e)

noncomputable def multiplicationCoordinateBank {K E : Type} [Field K] [Field E]
    [Algebra K E] {e : ℕ} (D : CoordinateSystem K E e) :
    PackedFamily (Fin e ⊕ Fin e) K e :=
  packFamily e (multiplicationCoordinateFamily D)

def addCoordinateDAG {K : Type} [CommSemiring K] {e : ℕ} (i : Fin e) :
    FiniteDAG (Fin e ⊕ Fin e) K :=
  ⟨3,
    .snoc
      (.snoc
        (.snoc .nil (.input (.inl i)))
        (.input (.inr i)))
      (.add (Fin.castSucc (Fin.last 0)) (Fin.last 1)),
    Fin.last 2⟩

def wireCoordinateFamily {K : Type} [CommSemiring K] {e : ℕ} :
    Fin e → FiniteDAG (Fin e ⊕ Fin e) K :=
  fun i => inputDAG (.inl i)

def wireCoordinateBank {K : Type} [CommSemiring K] {e : ℕ} :
    PackedFamily (Fin e ⊕ Fin e) K e :=
  packFamily e wireCoordinateFamily

def addCoordinateFamily {K : Type} [CommSemiring K] {e : ℕ} :
    Fin e → FiniteDAG (Fin e ⊕ Fin e) K :=
  fun i => addCoordinateDAG i

def addCoordinateBank {K : Type} [CommSemiring K] {e : ℕ} :
    PackedFamily (Fin e ⊕ Fin e) K e :=
  packFamily e addCoordinateFamily

/-- A recursively translated shared coordinate bank for a source program. -/
structure CoordinateProgram (τ K : Type) (e m : ℕ) where
  size : ℕ
  program : OrderedProgram τ K size
  output : Fin m → Fin e → Fin size

def appendCoordinateBlock {τ K : Type} [CommSemiring K] {e k : ℕ}
    (previous : CoordinateProgram τ K e k) (bank : PackedFamily τ K e) :
    CoordinateProgram τ K e (k + 1) where
  size := previous.size + bank.size
  program := OrderedProgram.append previous.program bank.nodes
  output := fun g c =>
    Fin.lastCases
      (Fin.natAdd previous.size (bank.output c))
      (fun j => Fin.castAdd bank.size (previous.output j c)) g

def substituteCoordinateBlock {τ K : Type} [CommSemiring K] {e k : ℕ}
    (previous : CoordinateProgram τ K e k)
    (bank : PackedFamily (Fin e ⊕ Fin e) K e)
    (replacement : (Fin e ⊕ Fin e) → Fin previous.size) :
    CoordinateProgram τ K e (k + 1) where
  size := previous.size + bank.size
  program := OrderedProgram.substituteProgram previous.program replacement bank.nodes
  output := fun g c =>
    Fin.lastCases
      (Fin.natAdd previous.size (bank.output c))
      (fun j => Fin.castAdd bank.size (previous.output j c)) g

end P06SubfieldNormCircuit

namespace P06SubfieldNormCircuit

open P06TwoTreeCircuit Module MvPolynomial

variable {K E σ : Type} [Field K] [Field E] [Algebra K E] {e m t r : ℕ}

/-- Normalize a finite basis by its first vector. This is existence, not a
    uniform algorithm for finding a finite-field presentation. -/
noncomputable def normalizedSystem (K E : Type) [Field K] [Field E] [Algebra K E]
    [Finite E] : {D : CoordinateSystem K E (finrank K E) //
      D.basis ⟨0, Module.finrank_pos⟩ = 1} := by
  let b := Module.finBasis K E
  let i : Fin (finrank K E) := ⟨0, Module.finrank_pos⟩
  let u := LinearEquiv.smulOfNeZero E E (b i)⁻¹ (inv_ne_zero (b.ne_zero i))
  let c := b.map (u.restrictScalars K)
  refine ⟨⟨c, fun a b j => c.repr (c a * c b) j, fun _ _ _ => rfl⟩, ?_⟩
  change c i = 1
  rw [show c = b.map (u.restrictScalars K) from rfl, Basis.map_apply]
  change (b i)⁻¹ * b i = 1
  exact inv_mul_cancel₀ (b.ne_zero i)

/-- Relabel only literal payloads, preserving all sharing and node indices. -/
def mapLiterals {A B : Type} (f : A → B) :
    {n : ℕ} → OrderedProgram σ A n → OrderedProgram σ B n
  | _, .nil => .nil
  | _, .snoc p op => .snoc (mapLiterals f p) (match op with
    | .input x => .input x
    | .wire a => .wire a
    | .constant c => .constant (f c)
    | .add a b => .add a b
    | .mul a b => .mul a b)

abbrev BinaryWord (n : ℕ) := Fin n → ZMod 2

/-- Count the literal payload only (not addresses or instruction tags). -/
def literalCount {A : Type} : {n : ℕ} → OrderedProgram σ A n → ℕ
  | _, .nil => 0
  | _, .snoc p op => literalCount p + match op with
    | .constant _ => 1
    | _ => 0

variable [Algebra (ZMod 2) K] [Algebra (ZMod 2) E]
    (A : Basis (Fin r) (ZMod 2) K) (B : Basis (Fin t) (ZMod 2) E)
    (D : CoordinateSystem K E e)

/-- Every precomputed matrix entry is stored as an r-bit word. -/
noncomputable def conversionMatrix (i : Fin e) (j : Fin t) : BinaryWord r :=
  A.equivFun (D.coord (B j) i)

/-- One addition per input bit; a zero bit loads zero, a one bit loads the
    corresponding decoded matrix entry. The resulting circuit is closed. -/
noncomputable def conversionDAG (table : Fin t → BinaryWord r) (w : BinaryWord t) :
    List (Fin t) → FiniteDAG Empty K
  | [] => constantDAG 0
  | j :: js => addDAG (constantDAG (if w j = 0 then 0 else A.equivFun.symm (table j)))
      (conversionDAG table w js)

noncomputable def literalCoordinate (w : BinaryWord t) (i : Fin e) : FiniteDAG Empty K :=
  conversionDAG A (conversionMatrix A B D i) w Finset.univ.toList

/-- Actual closed arithmetic programs used to convert each literal, with no
    sharing assumed between distinct occurrences of the same word. -/
noncomputable def literalWork : {n : ℕ} → OrderedProgram σ (BinaryWord t) n → ℕ
  | _, .nil => 0
  | _, .snoc p op => literalWork p + match op with
    | .constant w => familyNodeCount e (literalCoordinate A B D w)
    | _ => 0

/-- The multiplication block reads fixed-width entries, not arbitrary E literals. -/
noncomputable def productTable (a b i : Fin e) : BinaryWord r :=
  A.equivFun (D.multiplication a b i)

noncomputable def storedSystem : CoordinateSystem K E e where
  basis := D.basis
  multiplication a b i := A.equivFun.symm (productTable A D a b i)
  multiplication_spec a b i := by simp [productTable, D.multiplication_spec]

/-- Translation from word literals. The only external field data used in
    producing the gates are the two tables and the K word presentation. -/
noncomputable def compileWords (one : Fin e) :
    {n : ℕ} → OrderedProgram σ (BinaryWord t) n → CoordinateProgram σ K e n
  | _, .nil => ⟨0, .nil, fun i => Fin.elim0 i⟩
  | _, .snoc p op =>
    let prev := compileWords one p
    match op with
    | .input x => appendCoordinateBlock prev
        (packFamily e fun i => if i = one then inputDAG x else constantDAG 0)
    | .constant w => appendCoordinateBlock prev (packFamily e fun i =>
        constantDAG ((literalCoordinate A B D w i).eval (RingHom.id K) Empty.elim))
    | .wire a => substituteCoordinateBlock prev wireCoordinateBank
        (Sum.elim (prev.output a) (prev.output a))
    | .add a b => substituteCoordinateBlock prev addCoordinateBank
        (Sum.elim (prev.output a) (prev.output b))
    | .mul a b => substituteCoordinateBlock prev (multiplicationCoordinateBank (storedSystem A D))
        (Sum.elim (prev.output a) (prev.output b))

end P06SubfieldNormCircuit

namespace P06SubfieldNorm

/-- Coefficientwise action of a ring automorphism; variables and exponents stay fixed. -/
noncomputable def coefficientMap {R : Type*} {ι : Type*} [CommSemiring R]
    [DecidableEq ι] (σ : R ≃+* R) (p : MvPolynomial ι R) : MvPolynomial ι R :=
  MvPolynomial.map σ p

abbrev SlotVars (n : ℕ) := Sum (Fin n) (Fin n)
abbrev TargetVars (n : ℕ) := Fin n
abbrev SlotPoly (n : ℕ) := MvPolynomial (SlotVars n) (ZMod 2)
abbrev TargetPoly (n : ℕ) := MvPolynomial (TargetVars n) (ZMod 2)

noncomputable def sourceZeroMap (n : ℕ) : SlotVars n → TargetPoly n :=
  Sum.elim (fun i => (MvPolynomial.X i : TargetPoly n)) (fun _ => 0)
noncomputable def sourceGeneratorMap (n : ℕ) : SlotVars n → TargetPoly n :=
  Sum.elim (fun i => (MvPolynomial.X i : TargetPoly n))
    (fun i => (MvPolynomial.X i : TargetPoly n) ^ 2 + MvPolynomial.X i)
noncomputable def zeroSlotEval (n : ℕ) : SlotPoly n →+* TargetPoly n :=
  (MvPolynomial.aeval (sourceZeroMap n)).toRingHom
noncomputable def generatorSlotEval (n : ℕ) : SlotPoly n →+* TargetPoly n :=
  (MvPolynomial.aeval (sourceGeneratorMap n)).toRingHom
noncomputable def liftTargetPoly {n : ℕ} (N : TargetPoly n) : SlotPoly n :=
  MvPolynomial.rename Sum.inl N

theorem target_add_self_eq_zero (n : ℕ) (x : TargetPoly n) : x + x = 0 := by
  have hcoef : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have htwo : (2 : TargetPoly n) = 0 := by
    change MvPolynomial.C (2 : ZMod 2) = 0
    rw [hcoef]
    simp
  calc x + x = (2 : TargetPoly n) * x := by ring
    _ = 0 := by rw [htwo]; simp

/-- The geometric factor in the one-variable target polynomial ring. -/
noncomputable def targetGeomSum (n : ℕ) : TargetPoly 1 :=
  ∑ i ∈ Finset.range n, (MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ i

theorem target_boolean_generator_times_geom (n : ℕ) :
    ((MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ 2 +
      MvPolynomial.X (0 : Fin 1)) * targetGeomSum n =
      (MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ (n + 1) +
        MvPolynomial.X (0 : Fin 1) := by
  have hcoef : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  have htwo : (2 : TargetPoly 1) = 0 := by
    change MvPolynomial.C (2 : ZMod 2) = 0
    rw [hcoef]
    simp
  induction n with
  | zero => simp [targetGeomSum, ← two_mul, htwo]
  | succ n ih =>
      simp only [targetGeomSum, Finset.sum_range_succ] at ih ⊢
      calc
        ((MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ 2 +
            MvPolynomial.X (0 : Fin 1)) *
            ((∑ i ∈ Finset.range n, (MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ i) +
              (MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ n) =
            ((MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ 2 +
                MvPolynomial.X (0 : Fin 1)) *
                (∑ i ∈ Finset.range n, (MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ i) +
              ((MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ 2 +
                MvPolynomial.X (0 : Fin 1)) *
                (MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ n := by ring
        _ = ((MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ (n + 1) +
              MvPolynomial.X (0 : Fin 1)) +
              ((MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ 2 +
                MvPolynomial.X (0 : Fin 1)) *
                (MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ n := by rw [ih]
        _ = (MvPolynomial.X (0 : Fin 1) : TargetPoly 1) ^ (n + 1 + 1) +
              MvPolynomial.X (0 : Fin 1) := by
          rw [pow_succ]
          ring_nf
          simp [htwo]

/-- A factor with its multilinear reduction and exact Boolean-generator
quotient. -/
structure FactorData (R : Type*) [Semiring R] where
  factor : R
  reduction : R
  quotient : R
  generator : R
  identity : factor + reduction = generator * quotient
/-- Geometric quotient for an arbitrary target coordinate, obtained by
renaming the already proved univariate polynomial identity. -/
noncomputable def targetGeomSumAt {n : ℕ} (i : Fin n) (a : ℕ) : TargetPoly n :=
  ∑ k ∈ Finset.range a, (MvPolynomial.X i : TargetPoly n) ^ k

theorem target_boolean_generator_times_geom_at {n : ℕ} (i : Fin n) (a : ℕ) :
    ((MvPolynomial.X i : TargetPoly n) ^ 2 + MvPolynomial.X i) *
        targetGeomSumAt i a =
      (MvPolynomial.X i : TargetPoly n) ^ (a + 1) + MvPolynomial.X i := by
  let f : TargetPoly 1 →+* TargetPoly n :=
    (MvPolynomial.rename (fun _ : Fin 1 => i)).toRingHom
  have h := congrArg f (target_boolean_generator_times_geom a)
  simpa [f, targetGeomSumAt, targetGeomSum, map_mul, map_add, map_sum,
    map_pow, MvPolynomial.rename_X] using h

/-- A coordinate of a monomial, its multilinear reduction, and its local
Boolean-generator quotient. -/
noncomputable def monomialCoordinateData {n : ℕ}
    (e : Fin n →₀ ℕ) (i : Fin n) : FactorData (TargetPoly n) where
  factor := (MvPolynomial.X i : TargetPoly n) ^ e i
  reduction := if e i = 0 then 1 else MvPolynomial.X i
  quotient := if 2 ≤ e i then targetGeomSumAt i (e i - 1) else 0
  generator := (MvPolynomial.X i : TargetPoly n) ^ 2 + MvPolynomial.X i
  identity := by
    by_cases h0 : e i = 0
    · simp [h0, target_add_self_eq_zero]
    · by_cases h1 : e i = 1
      · simp [h0, h1, target_add_self_eq_zero]
      · have h2 : 2 ≤ e i := by omega
        simp only [h0, h2, if_true]
        have heq : (e i - 1) + 1 = e i := Nat.sub_add_cancel (by omega)
        simpa [h0, h2, heq] using
          (target_boolean_generator_times_geom_at i (e i - 1)).symm

/-- The ordered coordinate list used to decompose a finitely supported
multivariate monomial. -/
noncomputable def monomialCoordinateList {n : ℕ} : List (Fin n) :=
  Finset.univ.toList

noncomputable def coordinateReductionProduct {n : ℕ} (e : Fin n →₀ ℕ) :
    List (Fin n) → TargetPoly n
  | [] => 1
  | i :: is => (monomialCoordinateData e i).reduction *
      coordinateReductionProduct e is

/-- Coordinate-indexed source repair of a monomial's factor-by-factor
Boolean reduction. -/
noncomputable def monomialSourceRepair {n : ℕ} (e : Fin n →₀ ℕ) :
    List (Fin n) → SlotPoly n
  | [] => 0
  | i :: is =>
      (MvPolynomial.X (Sum.inr i) : SlotPoly n) *
          liftTargetPoly
            ((monomialCoordinateData e i).quotient *
              coordinateReductionProduct e is) +
        liftTargetPoly ((monomialCoordinateData e i).factor) *
          monomialSourceRepair e is

/-- Squarefree representative associated to a finitely supported exponent. -/
noncomputable def squarefreeMonomial {n : ℕ} (e : Fin n →₀ ℕ) : TargetPoly n :=
  coordinateReductionProduct e monomialCoordinateList

end P06SubfieldNorm

namespace P06RankedConvolution

open scoped BigOperators

variable {n : ℕ} {R : Type*} [CommRing R]

abbrev Subsets (n : ℕ) := Finset (Fin n)

end P06RankedConvolution

namespace P06RankedCircuit

open P06TwoTreeCircuit   P06RankedConvolution

abbrev Sub (n : ℕ) := Finset (Fin n)

end P06RankedCircuit

namespace P06SlotLinearity

open P06SubfieldNorm MvPolynomial

noncomputable section

/-- Source polynomials homogeneous and linear in the Boolean-generator slots. -/
def slotForm {n : ℕ} (coeff : Fin n → TargetPoly n) : SlotPoly n :=
  ∑ i, (X (Sum.inr i) : SlotPoly n) * liftTargetPoly (coeff i)

def SlotLinear {n : ℕ} (p : SlotPoly n) : Prop :=
  ∃ coeff : Fin n → TargetPoly n, p = slotForm coeff

end
end P06SlotLinearity

namespace P06FieldSlotRepair

open P06SubfieldNorm P06SlotLinearity MvPolynomial

noncomputable section

variable (K : Type*) [Field K] [CharP K 2]

abbrev FieldTarget (n : ℕ) := MvPolynomial (Fin n) K
abbrev FieldSource (n : ℕ) := MvPolynomial (SlotVars n) K

def baseMap : ZMod 2 →+* K := ZMod.castHom (dvd_rfl : 2 ∣ 2) K

def fieldZeroMap (n : ℕ) : SlotVars n → FieldTarget K n :=
  Sum.elim (fun i => MvPolynomial.X i) (fun _ => 0)

def fieldGeneratorMap (n : ℕ) : SlotVars n → FieldTarget K n :=
  Sum.elim (fun i => MvPolynomial.X i)
    (fun i => (MvPolynomial.X i : FieldTarget K n) ^ 2 + MvPolynomial.X i)

def fieldZeroEval (n : ℕ) : FieldSource K n →+* FieldTarget K n :=
  (MvPolynomial.aeval (fieldZeroMap K n)).toRingHom

def fieldGeneratorEval (n : ℕ) : FieldSource K n →+* FieldTarget K n :=
  (MvPolynomial.aeval (fieldGeneratorMap K n)).toRingHom

def fieldLift {n : ℕ} (p : FieldTarget K n) : FieldSource K n :=
  MvPolynomial.rename Sum.inl p

def mapSlot {n : ℕ} (p : SlotPoly n) : FieldSource K n :=
  MvPolynomial.map (baseMap K) p

def mapTarget {n : ℕ} (p : TargetPoly n) : FieldTarget K n :=
  MvPolynomial.map (baseMap K) p

def fieldMonomialRepair {n : ℕ} (e : Fin n →₀ ℕ) : FieldSource K n :=
  mapSlot K (monomialSourceRepair e monomialCoordinateList)

def fieldMonomialReduced {n : ℕ} (e : Fin n →₀ ℕ) : FieldTarget K n :=
  mapTarget K (squarefreeMonomial e)

def fieldRepair {n : ℕ} (p : FieldTarget K n) : FieldSource K n :=
  ∑ e ∈ p.support, MvPolynomial.C (MvPolynomial.coeff e p) * fieldMonomialRepair K e

def fieldSquarefree {n : ℕ} (p : FieldTarget K n) : FieldTarget K n :=
  ∑ e ∈ p.support, MvPolynomial.C (MvPolynomial.coeff e p) * fieldMonomialReduced K e

def fieldSlotForm {n : ℕ} (coeff : Fin n → FieldTarget K n) : FieldSource K n :=
  ∑ i, (MvPolynomial.X (Sum.inr i) : FieldSource K n) * fieldLift K (coeff i)

def FieldSlotLinear {n : ℕ} (p : FieldSource K n) : Prop :=
  ∃ coeff : Fin n → FieldTarget K n, p = fieldSlotForm K coeff

theorem fieldSlotLinear_zero {n : ℕ} : FieldSlotLinear K (0 : FieldSource K n) := by
  refine ⟨fun _ => 0, ?_⟩
  simp [fieldSlotForm, fieldLift]

theorem fieldSlotLinear_add {n : ℕ} {p q : FieldSource K n}
    (hp : FieldSlotLinear K p) (hq : FieldSlotLinear K q) :
    FieldSlotLinear K (p + q) := by
  obtain ⟨a, rfl⟩ := hp
  obtain ⟨b, rfl⟩ := hq
  refine ⟨fun i => a i + b i, ?_⟩
  simp [fieldSlotForm, fieldLift, map_add, mul_add, Finset.sum_add_distrib]

theorem fieldSlotLinear_scale {n : ℕ} (a : FieldTarget K n) {p : FieldSource K n}
    (hp : FieldSlotLinear K p) : FieldSlotLinear K (fieldLift K a * p) := by
  obtain ⟨coeff, rfl⟩ := hp
  refine ⟨fun i => a * coeff i, ?_⟩
  simp only [fieldSlotForm, fieldLift, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

end
end P06FieldSlotRepair

namespace P06BlockMerge

open P06RankedConvolution

/-- The two substitution maps and the slot-linear subspace of a repair system. -/
structure RepairContext (A T : Type) [CommRing A] [CommRing T] where
  embed : T →+* A
  zeroEval : A →+* T
  boolEval : A →+* T
  zero_embed : ∀ t, zeroEval (embed t) = t
  bool_embed : ∀ t, boolEval (embed t) = t
  char_two : ∀ t : T, t + t = 0
  linear : A → Prop
  linear_zero : linear 0
  linear_add : ∀ {a b}, linear a → linear b → linear (a + b)
  linear_scale : ∀ (t : T) {a}, linear a → linear (embed t * a)

structure State (r : ℕ) (A T : Type) where
  raw : Subsets r → T
  reduced : Subsets r → T
  repair : Subsets r → A

end P06BlockMerge

namespace P06MergeCircuit

open P06TwoTreeCircuit  P06RankedCircuit P06RankedConvolution
   P06BlockMerge

inductive Output where
  | raw | reduced | repair
  deriving DecidableEq

end P06MergeCircuit

namespace P06IteratedMergeCircuit

open P06TwoTreeCircuit  P06RankedCircuit P06RankedConvolution
   P06BlockMerge P06MergeCircuit

def stateOutput {r : ℕ} {A T : Type} [CommRing A] [CommRing T]
    (ctx : RepairContext A T) (state : State r A T) : Output × Sub r → A
  | (.raw, s) => ctx.embed (state.raw s)
  | (.reduced, s) => ctx.embed (state.reduced s)
  | (.repair, s) => state.repair s

end P06IteratedMergeCircuit

namespace P06FieldBlockMerge

open P06SubfieldNorm P06RankedConvolution P06BlockMerge P06FieldSlotRepair MvPolynomial

noncomputable section

variable (K : Type) [Field K] [CharP K 2]

theorem field_target_add_self (n : ℕ) (p : FieldTarget K n) : p + p = 0 := by
  have htwo : (2 : FieldTarget K n) = 0 := by
    change MvPolynomial.C (2 : K) = 0
    have hc : (2 : K) = 0 := CharP.cast_eq_zero K 2
    rw [hc]
    simp
  calc
    p + p = (2 : FieldTarget K n) * p := by ring
    _ = 0 := by rw [htwo]; simp

def fieldContext (n : ℕ) : RepairContext (FieldSource K n) (FieldTarget K n) where
  embed := (MvPolynomial.rename (Sum.inl : Fin n → SlotVars n)).toRingHom
  zeroEval := fieldZeroEval K n
  boolEval := fieldGeneratorEval K n
  zero_embed p := by
    simp [fieldZeroEval, fieldZeroMap, MvPolynomial.bind₁_rename]
  bool_embed p := by
    simp [fieldGeneratorEval, fieldGeneratorMap, MvPolynomial.bind₁_rename]
  char_two := field_target_add_self K n
  linear := FieldSlotLinear K
  linear_zero := fieldSlotLinear_zero K
  linear_add := fieldSlotLinear_add K
  linear_scale := fieldSlotLinear_scale K

def fieldInitial (r n : ℕ) : State r (FieldSource K n) (FieldTarget K n) where
  raw s := if s = ∅ then 1 else 0
  reduced s := if s = ∅ then 1 else 0
  repair _ := 0

end
end P06FieldBlockMerge

namespace P06FieldNormExpansion

open P06SubfieldNorm P06RankedConvolution P06BlockMerge P06FieldSlotRepair
  P06FieldBlockMerge   MvPolynomial

noncomputable section
variable (K : Type) [Field K] [CharP K 2]

def factorBlock {r n : ℕ} (f : Fin r → FieldTarget K n) : Subsets r → FieldTarget K n :=
  fun s => ∏ j ∈ s, f j

def coefficientOrbitBlock {r n : ℕ} (σ : K ≃+* K) (p : FieldTarget K n) :
    Fin r → FieldTarget K n := fun j => coefficientMap (σ ^ j.val) p

end
end P06FieldNormExpansion

namespace P06FrobeniusOrbit

open scoped BigOperators

variable {R : Type} [CommMonoid R]

/-- Product of the first n iterates of a multiplicative endomorphism. -/
def orbitProduct (θ : R →* R) (n : ℕ) (x : R) : R :=
  ∏ i ∈ Finset.range n, ((θ : R → R)^[i]) x

end P06FrobeniusOrbit

namespace P06CoefficientFrobenius

open MvPolynomial P06FrobeniusOrbit

variable {σ K E : Type} [CommSemiring K] [CommSemiring E]

noncomputable def coefficientMap (θ : E →+* E) : MvPolynomial σ E →+* MvPolynomial σ E :=
  MvPolynomial.map θ

end P06CoefficientFrobenius

namespace P06FiniteOrbitValue

open MvPolynomial P06SubfieldNorm P06FieldSlotRepair
   P06FrobeniusOrbit

variable (K : Type) [Field K] [Fintype K] [CharP K 2]

noncomputable section

local instance : Algebra (ZMod 2) K := ZMod.algebra K 2

def finiteFrobenius : K ≃+* K :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) K).toRingEquiv

end
end P06FiniteOrbitValue

namespace P06NormCertificate

open MvPolynomial P06SubfieldNorm
open P06FrobeniusOrbit P06CoefficientFrobenius

variable {E : Type} [Field E] [Fintype E] [CharP E 2]

noncomputable section

def bitEmbed : ZMod 2 →+* E := ZMod.castHom (dvd_refl 2) E

end
end P06NormCertificate

namespace P06ProjectiveOriginalInput

open MvPolynomial P06FieldSlotRepair P06NormCertificate P06SubfieldNorm P06SlotLinearity
  P06FiniteOrbitValue  P06FieldBlockMerge
  P06RankedCircuit  P06MergeCircuit P06IteratedMergeCircuit

  P06FrobeniusOrbit

noncomputable section
variable {K E : Type} [Field K] [CharP K 2] [Field E]

theorem original_blocks_nonempty {B n : ℕ} (blocks : Fin B → MvPolynomial (Fin n) E)
    (hnonzero : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (∑ i, blocks i) ≠ 0) : 0 < B := by
  by_contra h
  have hz : B = 0 := by omega
  subst B
  have hn := hnonzero (fun _ => 0) (fun _ => Or.inl rfl)
  simp at hn

def firstOriginalBlock {B n : ℕ} (blocks : Fin B → MvPolynomial (Fin n) E)
    (hnonzero : ∀ v : Fin n → E, (∀ i, v i = 0 ∨ v i = 1) →
      MvPolynomial.eval v (∑ i, blocks i) ≠ 0) : Fin B :=
  ⟨0, original_blocks_nonempty blocks hnonzero⟩

end
end P06ProjectiveOriginalInput

namespace P06LocalBlockCircuit

open MvPolynomial P06TwoTreeCircuit P06SubfieldNorm P06FieldSlotRepair
  P06FieldBlockMerge

variable (K : Type) [Field K] [CharP K 2]

namespace Expr

end Expr

namespace Expr

end Expr

open P06TwoTreeCircuit P06SubfieldNorm P06FieldSlotRepair
  P06FieldNormExpansion  P06RankedConvolution
  P06RankedCircuit P06MergeCircuit P06IteratedMergeCircuit  MvPolynomial

namespace Expr

end Expr

namespace Expr

end Expr

inductive LocalComponent where
  | orbitFactor
  | multilinear
  | repair
  deriving DecidableEq

abbrev LocalLabel (r : ℕ) := LocalComponent × Subsets r

noncomputable def localOrbitProduct {r k : ℕ} (σ : K ≃+* K)
    (p : FieldTarget K k) (s : Subsets r) : FieldTarget K k :=
  factorBlock K (coefficientOrbitBlock K σ p) s

noncomputable def localOutputPolynomial {r k : ℕ} (σ : K ≃+* K)
    (p : FieldTarget K k) : LocalLabel r → FieldSource K k
  | (.orbitFactor, s) => fieldLift K (localOrbitProduct K σ p s)
  | (.multilinear, s) =>
      fieldLift K (fieldSquarefree K (localOrbitProduct K σ p s))
  | (.repair, s) => fieldRepair K (localOrbitProduct K σ p s)

namespace Expr

end Expr

instance : Fintype P06MergeCircuit.Output where
  elems := {P06MergeCircuit.Output.raw, P06MergeCircuit.Output.reduced,
    P06MergeCircuit.Output.repair}
  complete := by intro x; cases x <;> simp

abbrev LocalBankKey (B r : ℕ) :=
  (Option (Fin B) × (P06MergeCircuit.Output × P06RankedCircuit.Sub r)) ⊕
    (P06MergeCircuit.Output × P06RankedCircuit.Sub r)

noncomputable def localBankKeyEquiv (B r : ℕ) :
    Fin (Fintype.card (LocalBankKey B r)) ≃ LocalBankKey B r :=
  (Fintype.equivFin (LocalBankKey B r)).symm

def localComponentOfOutput : P06MergeCircuit.Output → LocalComponent
  | .raw => .orbitFactor
  | .reduced => .multilinear
  | .repair => .repair

noncomputable def localBankPolynomial {B r n : ℕ} (σ : K ≃+* K)
    (blocks : Fin B → FieldTarget K n) : LocalBankKey B r → FieldSource K n
  | .inl (.some i, (out, s)) =>
      localOutputPolynomial K σ (blocks i) (localComponentOfOutput out, s)
  | .inl (.none, _) => 0
  | .inr x => stateOutput (fieldContext K n) (fieldInitial K r n) x

end P06LocalBlockCircuit

namespace P06ProjectiveCoordinateRoot

open MvPolynomial Module P06TwoTreeCircuit P06SubfieldNormCircuit P06SubfieldNorm
  P06ProjectiveOriginalInput  P06FieldSlotRepair
  P06LocalBlockCircuit P06NormCertificate P06SlotLinearity P06FiniteOrbitValue
   P06RankedCircuit  P06MergeCircuit
  P06IteratedMergeCircuit  P06FrobeniusOrbit

noncomputable section
variable {K E : Type} [Field K] [CharP K 2] [Field E] [CharP E 2] [Algebra K E]
  {b n r m d : ℕ}

def poly {F σ : Type} [Field F] (p : FiniteDAG σ F) : MvPolynomial σ F := p.eval C X

/-- Two literal nodes, one multiplication and one addition. -/
def affine {σ : Type} (p : FiniteDAG σ E) (c k : E) : FiniteDAG σ E :=
  ⟨p.size + 4,
    .snoc (.snoc (.snoc (.snoc p.nodes (.constant c))
      (.mul (Fin.last p.size) p.output.castSucc)) (.constant k))
        (.add (Fin.last (p.size + 1)).castSucc (Fin.last (p.size + 2))),
    Fin.last (p.size + 3)⟩

def adjusted (a : E) (p : Fin b → FiniteDAG (Fin n) E) (first i : Fin b) :=
  let c := fun j => a⁻¹ * (p j).eval (RingHom.id E) 0
  affine (p i) a⁻¹ (-c i + if i = first then ∑ j, c j else 0)

section Translate

variable [Finite E] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E]
  (A : Basis (Fin r) (ZMod 2) K) (B : Basis (Fin m) (ZMod 2) E)
  {σ : Type}

def compiled (p : FiniteDAG σ E) : FiniteDAG σ K :=
  let one : Fin (finrank K E) := ⟨0, Module.finrank_pos⟩
  let t := compileWords A B (normalizedSystem K E).val one (mapLiterals B.equivFun p.nodes)
  ⟨t.size, mapLiterals A.equivFun.symm (mapLiterals A.equivFun t.program), t.output p.output one⟩

def work (p : FiniteDAG σ E) : ℕ :=
  literalWork A B (normalizedSystem K E).val (mapLiterals B.equivFun p.nodes) + (compiled A B p).size

def gates (e s : ℕ) := s * e + s * (e * (3 + 6 * (e * e)))

def workBudget (m e s : ℕ) := s * (e * (1 + 2 * m)) + gates e s

end Translate

/-- Support-sensitive cost of all local coefficient lists, including initial
    states and the unused sentinel. No sparsity is assumed for these products. -/
def localBudget [Fintype K] (r : ℕ) (blocks : Fin b → FieldTarget K n) : ℕ :=
  ∑ i : Fin (Fintype.card (LocalBankKey b r)),
    let q := localBankPolynomial K (finiteFrobenius K) blocks (localBankKeyEquiv b r i)
    q.support.card * (2 * q.totalDegree + 2 * Fintype.card (SlotVars n) + 4) + 1

def mergeBudget (b r e localSize : ℕ) :=
  localSize + b * ((20 * (r + 1) ^ 2 + 7) * 2 ^ r) + 4 + 10 * (Nat.log 2 e + 1)

def certificate (m d : ℕ) (q : FieldTarget E n) (repair : SlotPoly n) : Prop :=
  SlotLinear repair ∧ zeroSlotEval n repair = 0 ∧
  map (bitEmbed (E := E)) (generatorSlotEval n repair) =
    1 + orbitProduct (P06CoefficientFrobenius.coefficientMap (frobenius E 2)).toMonoidHom m q ∧
  repair.totalDegree ≤ m * d

def bitBasis : Basis (Fin 1) (ZMod 2) (ZMod 2) := Basis.singleton _ _

/-- Bits for conversion and multiplication tables, shared across the blocks. -/
def tableBits (sourceWidth targetWidth dimension : ℕ) :=
  (dimension * sourceWidth + dimension * dimension * dimension) * targetWidth

def payload {σ F : Type} (width : ℕ) (p : FiniteDAG σ F) :=
  literalCount p.nodes * width

variable [Fintype E] [Fintype K] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E]
  [IsScalarTower (ZMod 2) K E]

end
end P06ProjectiveCoordinateRoot


