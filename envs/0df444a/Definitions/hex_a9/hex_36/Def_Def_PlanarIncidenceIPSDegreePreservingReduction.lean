-- Prove2me | Definitions.hex_a9.hex_36.Def_Def_PlanarIncidenceIPSDegreePreservingReduction
-- name    : Def_PlanarIncidenceIPSDegreePreservingReduction
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:44:03.594203+00:00
-- url     : https://prove2.me/theorems/a936a238-d5da-5eaa-94fd-11f1d6c1c193
-- title:
--   Explicit CNFs, geometric incidence planarity, and uniform IPS certificate transformations
-- statement:
--   CNFs are lists of clauses and clauses are lists of literals, preserving repeated and complementary literal occurrences. Falsifying polynomials use full occurrence products. IPS generators include every clause falsifier and Boolean axiom x_i²+x_i; a certificate is an output of a topologically ordered finite division-free DAG satisfying the formal zero-placeholder and substituted-one identities. Semantic degree is total degree of the output polynomial. The incidence graph uses distinct clause-position and variable vertices; planarity is witnessed by injective rational vertex coordinates and finite polygonal edge paths with endpoint, simplicity, foreign-vertex and intersection constraints. FullClaim quantifies fixed polynomial-time machines, both certificate directions for every legal source certificate, and the stated output size and degree bounds. Empty clauses and empty CNFs are represented directly.
-- source:
--   Research candidate NOTE:268, GitLab commit ebb73b45440d942cd7b502b0edee1edd3120eb4b, P06 planarization and two-way degree-preserving reduction

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Rat.Cast.Order

namespace PlanarIncidenceIPSDegreePreservingReduction

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (ι : Type*) := MvPolynomial ι F2

/-- Arithmetic circuits are explicit, topologically ordered shared DAGs. -/
inductive Gate (ι : Type*) where
  | input (i : ι)
  | zero
  | one
  | add (left right : Nat)
  | mul (left right : Nat)
  deriving DecidableEq

structure ArithmeticDAG (ι : Type*) where
  gates : List (Gate ι)
  outputs : List Nat
  referencesEarlier : ∀ pos, ∀ hpos : pos < gates.length,
    match gates[pos]? with
    | some (.add a b) => a < pos ∧ b < pos
    | some (.mul a b) => a < pos ∧ b < pos
    | _ => True
  outputsValid : ∀ o ∈ outputs, o < gates.length

def gateValue {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (input : ι → R) (values : List R) : Gate ι → R
  | .input i => input i
  | .zero => 0
  | .one => 1
  | .add a b => values.getD a 0 + values.getD b 0
  | .mul a b => values.getD a 0 * values.getD b 0

def dagValues {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : ArithmeticDAG ι) (input : ι → R) : List R :=
  c.gates.foldl (fun values gate => values ++ [gateValue input values gate]) []

def dagOutput {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : ArithmeticDAG ι) (input : ι → R) (o : Nat) : R :=
  (dagValues c input).getD o 0

def dagPoly {ι : Type*} (c : ArithmeticDAG ι) (o : Nat) : Poly ι :=
  dagOutput c (fun i => MvPolynomial.X i) o

def dagGateCount {ι : Type*} (c : ArithmeticDAG ι) : Nat := c.gates.length

/-- Literal occurrences, rather than a set: repeats and complementary literals
remain distinct, and the size is exactly the number of listed occurrences. -/
abbrev Literal (n : Nat) := Fin n × Bool
abbrev Clause (n : Nat) := List (Literal n)
abbrev CNF (n : Nat) := List (Clause n)

def literalFalsity {n : Nat} (lit : Literal n) : Poly (Fin n) :=
  if lit.2 then 1 + MvPolynomial.X lit.1 else MvPolynomial.X lit.1

def clauseFalsity {n : Nat} (clause : Clause n) : Poly (Fin n) :=
  clause.foldr (fun lit acc => literalFalsity lit * acc) 1

def cnfFalsity {n : Nat} (φ : CNF n) (j : Fin φ.length) : Poly (Fin n) :=
  clauseFalsity (φ.get j)

def booleanAxiom {n : Nat} (i : Fin n) : Poly (Fin n) :=
  MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i

def booleanPoint {n : Nat} (a : Fin n → Bool) (i : Fin n) : F2 :=
  if a i then 1 else 0

def occurrenceCount {n : Nat} (φ : CNF n) : Nat :=
  φ.foldr (fun clause acc => clause.length + acc) 0

def maxWidth {n : Nat} (φ : CNF n) : Nat :=
  φ.foldr (fun clause acc => max clause.length acc) 0

def AllVariablesOccur {n : Nat} (φ : CNF n) : Prop :=
  ∀ i : Fin n, ∃ clause ∈ φ, i ∈ clause.map Prod.fst

def CNFSatisfiable {n : Nat} (φ : CNF n) : Prop :=
  ∃ a : Fin n → Bool, ∀ j : Fin φ.length,
    MvPolynomial.eval (booleanPoint a) (cnfFalsity φ j) = 0

def CNFUnsatisfiable {n : Nat} (φ : CNF n) : Prop :=
  ∀ a : Fin n → Bool, ∃ j : Fin φ.length,
    MvPolynomial.eval (booleanPoint a) (cnfFalsity φ j) = 1

/-- Vertices of the actual bipartite incidence graph. Clause vertices are indexed
by clause positions, so duplicate clauses still give distinct vertices. -/
abbrev Vertex (n m : Nat) := Sum (Fin n) (Fin m)

def IncidenceEdge {n : Nat} (φ : CNF n)
    (v w : Vertex n φ.length) : Prop :=
  ∃ (i : Fin n) (j : Fin φ.length), v = Sum.inl i ∧ w = Sum.inr j ∧
    i ∈ (φ.get j).map Prod.fst

def IncidenceAdjacency {n : Nat} (φ : CNF n) (v w : Vertex n φ.length) : Prop :=
  IncidenceEdge φ v w ∨ IncidenceEdge φ w v

/-- A polygonal embedding is given by actual rational vertex locations and finite
polygonal edge paths. These conditions enforce distinct vertices, nondegenerate
simple paths, and prohibit intersections except at shared endpoints. The witness
is geometric data, not a free proposition parameter. -/
abbrev Point := ℚ × ℚ

def cross (a b c : Point) : ℚ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def pointOnSegment (p a b : Point) : Prop :=
  cross a b p = 0 ∧ min a.1 b.1 ≤ p.1 ∧ p.1 ≤ max a.1 b.1 ∧
    min a.2 b.2 ≤ p.2 ∧ p.2 ≤ max a.2 b.2

def PathRealization (path : List Point) : Set Point :=
  {p | ∃ k, ∃ hk : k + 1 < path.length,
    pointOnSegment p (path.get ⟨k, by omega⟩) (path.get ⟨k + 1, hk⟩)}

structure PlanarEmbedding {n : Nat} (φ : CNF n) where
  vertexPoint : Vertex n φ.length → Point
  edgePath : ∀ v w : Vertex n φ.length, IncidenceEdge φ v w → List Point
  verticesInjective : Function.Injective vertexPoint
  pathEndpoints : ∀ v w h,
    (edgePath v w h).length ≥ 2 ∧
    (edgePath v w h).head? = some (vertexPoint v) ∧
    (edgePath v w h).getLast? = some (vertexPoint w)
  pathsSimple : ∀ v w h, (edgePath v w h).Nodup
  noForeignVertexOnEdge : ∀ v w h u,
    u ≠ v → u ≠ w → vertexPoint u ∉ PathRealization (edgePath v w h)
  edgeIntersectionsAreCommonEndpoints : ∀ v w h x y hxy,
    (v ≠ x ∨ w ≠ y) →
    ∀ p, p ∈ PathRealization (edgePath v w h) →
      p ∈ PathRealization (edgePath x y hxy) →
      p = vertexPoint v ∨ p = vertexPoint w ∨
        (p = vertexPoint x ∧ (x = v ∨ x = w)) ∨
        (p = vertexPoint y ∧ (y = v ∨ y = w))
  simpleEdgePaths : ∀ v w h p k l,
    k + 1 < (edgePath v w h).length →
    l + 1 < (edgePath v w h).length →
    k + 1 < l →
    pointOnSegment p ((edgePath v w h).getD k (0, 0))
      ((edgePath v w h).getD (k + 1) (0, 0)) →
    pointOnSegment p ((edgePath v w h).getD l (0, 0))
      ((edgePath v w h).getD (l + 1) (0, 0)) → False
  adjacentSegmentsMeetOnlyAtJoint : ∀ v w h p k,
    k + 2 < (edgePath v w h).length →
    pointOnSegment p ((edgePath v w h).getD k (0, 0))
      ((edgePath v w h).getD (k + 1) (0, 0)) →
    pointOnSegment p ((edgePath v w h).getD (k + 1) (0, 0))
      ((edgePath v w h).getD (k + 2) (0, 0)) →
    p = (edgePath v w h).getD (k + 1) (0, 0)

abbrev IPSVariable (n m : Nat) := Sum (Fin n) (Sum (Fin m) (Fin n))
abbrev IPSPolynomial (n m : Nat) := Poly (IPSVariable n m)

def embedOriginalVariables {n m : Nat} (p : Poly (Fin n)) : IPSPolynomial n m :=
  MvPolynomial.rename (fun i : Fin n => (Sum.inl i : IPSVariable n m)) p

def clausePlaceholder {n m : Nat} (j : Fin m) : IPSPolynomial n m :=
  MvPolynomial.X (Sum.inr (Sum.inl j))

def booleanPlaceholder {n m : Nat} (i : Fin n) : IPSPolynomial n m :=
  MvPolynomial.X (Sum.inr (Sum.inr i))

def zeroPlaceholderSubstitution {n m : Nat} : IPSVariable n m → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 0

def generatorSubstitution {n : Nat} (φ : CNF n) :
    IPSVariable n φ.length → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl j) => cnfFalsity φ j
  | Sum.inr (Sum.inr i) => booleanAxiom i

def FormalIPSCertificate {n : Nat} (φ : CNF n)
    (c : ArithmeticDAG (IPSVariable n φ.length)) (o : Nat) : Prop :=
  o ∈ c.outputs ∧
    MvPolynomial.aeval (zeroPlaceholderSubstitution (n := n) (m := φ.length))
      (dagPoly c o) = 0 ∧
    MvPolynomial.aeval (generatorSubstitution φ) (dagPoly c o) = 1

def semanticDegree {n m : Nat} (c : ArithmeticDAG (IPSVariable n m)) (o : Nat) : Nat :=
  MvPolynomial.totalDegree (dagPoly c o)

def natBits (n : Nat) : List Bool :=
  let digits := (Nat.toDigits 2 n).map (fun c => c == '1')
  List.replicate digits.length true ++ [false] ++ digits

def literalBits {n : Nat} (lit : Literal n) : List Bool :=
  [lit.2] ++ natBits lit.1.val

def cnfBits {n : Nat} (φ : CNF n) : List Bool :=
  natBits n ++ natBits φ.length ++
    φ.flatMap (fun c => natBits c.length ++ c.flatMap literalBits)

def variableBits {n m : Nat} : IPSVariable n m → List Bool
  | Sum.inl i => [false, false] ++ natBits i.val
  | Sum.inr (Sum.inl j) => [false, true] ++ natBits j.val
  | Sum.inr (Sum.inr i) => [true, false] ++ natBits i.val

def gateBits {n m : Nat} : Gate (IPSVariable n m) → List Bool
  | .input v => [false, false] ++ variableBits v
  | .zero => [false, true, false]
  | .one => [false, true, true]
  | .add a b => [true, false] ++ natBits a ++ natBits b
  | .mul a b => [true, true] ++ natBits a ++ natBits b

def dagBits {n m : Nat} (c : ArithmeticDAG (IPSVariable n m)) (o : Nat) : List Bool :=
  natBits c.gates.length ++ c.gates.flatMap gateBits ++
    natBits c.outputs.length ++ c.outputs.flatMap natBits ++ natBits o

def frameBits (payload : List Bool) : List Bool := natBits payload.length ++ payload

def cnfAndDAGBits {n m : Nat} (φ : CNF n)
    (c : ArithmeticDAG (IPSVariable n m)) (o : Nat) : List Bool :=
  frameBits (cnfBits φ) ++ frameBits (dagBits c o)

def sourceAndCertificateBits {n m : Nat} (F : CNF n) (source : CNF m)
    (c : ArithmeticDAG (IPSVariable m source.length)) (o : Nat) : List Bool :=
  frameBits (cnfBits F) ++ cnfAndDAGBits source c o

/-! The exact transfer obligations are stated for every legal input certificate
in each direction. The fixed machines read framed CNF/certificate encodings and
output framed encodings; their outputs must decode to the certificates in the
claims below. -/
def FullClaim : Prop :=
  ∃ construct : Turing.TM2ComputableAux Bool Bool,
  ∃ forward : Turing.TM2ComputableAux Bool Bool,
  ∃ backward : Turing.TM2ComputableAux Bool Bool,
  ∃ K : Nat, ∀ (n : Nat) (F : CNF n), AllVariablesOccur F →
    maxWidth F ≤ 3 →
    ∃ (m : Nat) (G : CNF m) (_embedding : PlanarEmbedding G),
      (CNFSatisfiable F ↔ CNFSatisfiable G) ∧
      occurrenceCount G ≤ K * (occurrenceCount F + 1) ^ 2 ∧
      m ≤ K * (occurrenceCount F + 1) ^ 2 ∧
      G.length ≤ K * (occurrenceCount F + 1) ^ 2 ∧
      (cnfBits G).length ≤
        K * (occurrenceCount F + 1) ^ 2 *
          (Nat.log2 (K * (occurrenceCount F + 1) ^ 2 + 2) + 1) ∧
      maxWidth G ≤ 3 ∧
      Nonempty (Turing.TM2OutputsInTime construct.tm
        ((cnfBits F).map construct.inputAlphabet.invFun)
        (some ((cnfBits G).map construct.outputAlphabet.invFun))
        (K * ((cnfBits F).length + 2) ^ K)) ∧
      (∀ (cG : ArithmeticDAG (IPSVariable m G.length)) (oG : Nat),
        FormalIPSCertificate G cG oG →
        ∃ (cF : ArithmeticDAG (IPSVariable n F.length)) (oF : Nat),
          FormalIPSCertificate F cF oF ∧
          dagGateCount cF ≤ dagGateCount cG + K * (occurrenceCount F + 1) ^ 2 ∧
          (dagBits cF oF).length ≤
            K * ((dagBits cG oG).length + (occurrenceCount F + 1) ^ 2) *
              (Nat.log2 ((dagBits cG oG).length + (occurrenceCount F + 1) ^ 2 + 2) + 1) ∧
          semanticDegree cF oF ≤ 4 * semanticDegree cG oG ∧
          Nonempty (Turing.TM2OutputsInTime forward.tm
            ((sourceAndCertificateBits F G cG oG).map forward.inputAlphabet.invFun)
            (some ((cnfAndDAGBits F cF oF).map forward.outputAlphabet.invFun))
            (K * ((sourceAndCertificateBits F G cG oG).length + 2) ^ K))) ∧
      (∀ (cF : ArithmeticDAG (IPSVariable n F.length)) (oF : Nat),
        FormalIPSCertificate F cF oF →
        ∃ (cG : ArithmeticDAG (IPSVariable m G.length)) (oG : Nat),
          FormalIPSCertificate G cG oG ∧
          dagGateCount cG ≤ dagGateCount cF + K * (occurrenceCount F + 1) ^ 2 ∧
          (dagBits cG oG).length ≤
            K * ((dagBits cF oF).length + (occurrenceCount F + 1) ^ 2) *
              (Nat.log2 ((dagBits cF oF).length + (occurrenceCount F + 1) ^ 2 + 2) + 1) ∧
          semanticDegree cG oG ≤ 15 * semanticDegree cF oF ∧
          Nonempty (Turing.TM2OutputsInTime backward.tm
            ((sourceAndCertificateBits G F cF oF).map backward.inputAlphabet.invFun)
            (some ((cnfAndDAGBits G cG oG).map backward.outputAlphabet.invFun))
            (K * ((sourceAndCertificateBits G F cF oF).length + 2) ^ K)))

end
end PlanarIncidenceIPSDegreePreservingReduction


