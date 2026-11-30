-- Prove2me | Definitions.hex_4a.hex_2f.Def_T69P06StarDefinitions
-- name    : T69P06StarDefinitions
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:10:36.692224+00:00
-- url     : https://prove2.me/theorems/4a2f9a67-b889-5227-ae62-6a1417b46a8e
-- title:
--   Star CNF falsification polynomials, IPS identities, and joint semantic degree
-- statement:
--   Defines every retained star-CNF falsification polynomial, all three local falsification polynomials per prefix gate pᵢ=pᵢ₋₁(1+yᵢ), and Boolean axiom polynomials for every source variable. IPS inputs range over the disjoint sum of source and placeholder variables. Certificate validity is expressed by two exact free-polynomial-ring identities, and totalDegree counts both variable classes jointly. A shared-prefix recurrence specifies the linear-gate upper-bound certificate; the exact d=m lower/upper theorem remains Open.
-- source:
--   P06 candidate event P06:409; underlying star family P06:408; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype

set_option autoImplicit false

namespace P06StarDefinitions

abbrev F2 := ZMod 2

/-- Original variables: x, the star variables yᵢ, and the added prefix variables pᵢ.
The initial prefix p₀ is the constant 1, not a source variable. -/
inductive SourceVar (m : ℕ) where
  | x
  | y (i : Fin m)
  | p (i : Fin m)
  deriving DecidableEq, Fintype

/-- Independent placeholders for every original clause, every new definition clause,
    and every source-variable Boolean axiom. -/
inductive AxiomTag (m : ℕ) where
  | unitX
  | starBranch (i : Fin m)
  | wideFallback
  | prefixZImpliesPrevious (i : Fin m)
  | prefixZImpliesNotY (i : Fin m)
  | prefixPreviousAndNotYImpliesZ (i : Fin m)
  | boolean (v : SourceVar m)
  deriving DecidableEq, Fintype

abbrev Poly (σ : Type) := MvPolynomial σ F2
abbrev SourcePoly (m : ℕ) := Poly (SourceVar m)
abbrev IPSInput (m : ℕ) := Poly (Sum (SourceVar m) (AxiomTag m))

open MvPolynomial

/-- p₀ is 1; pᵢ (1 ≤ i ≤ m) is represented by the corresponding source variable. -/
noncomputable def prefixState (m : ℕ) : Fin (m + 1) → SourcePoly m :=
  Fin.cases (1 : SourcePoly m) (fun i => X (SourceVar.p i))

/-- Falsification polynomials of the original star CNF and the added local truth-table clauses.
All clauses are kept as distinct generators; in particular the wide fallback is retained. -/
noncomputable def axiomPolynomial (m : ℕ) : AxiomTag m → SourcePoly m
  | .unitX => 1 + X SourceVar.x
  | .starBranch i => X SourceVar.x * X (SourceVar.y i)
  | .wideFallback => X SourceVar.x * ∏ i : Fin m, (1 + X (SourceVar.y i))
  | .prefixZImpliesPrevious i =>
      X (SourceVar.p i) * (1 + prefixState m i.castSucc)
  | .prefixZImpliesNotY i => X (SourceVar.p i) * X (SourceVar.y i)
  | .prefixPreviousAndNotYImpliesZ i =>
      (1 + X (SourceVar.p i)) * prefixState m i.castSucc *
        (1 + X (SourceVar.y i))
  | .boolean v => (X v) ^ 2 + X v

/-- The two IPS identities are exact identities in the free polynomial ring.
The first substitutes zero for every clause/Boolean placeholder; the second substitutes
its actual falsification polynomial. -/
noncomputable def zeroPlaceholderSubstitution {m : ℕ} (C : IPSInput m) : SourcePoly m :=
  eval₂Hom (MvPolynomial.C : F2 →+* SourcePoly m)
    (Sum.elim (fun v => (X v : SourcePoly m)) (fun _ => (0 : SourcePoly m))) C

noncomputable def axiomSubstitution {m : ℕ} (C : IPSInput m) : SourcePoly m :=
  eval₂Hom (MvPolynomial.C : F2 →+* SourcePoly m)
    (Sum.elim (fun v => (X v : SourcePoly m)) (axiomPolynomial m)) C

noncomputable def isIPSCertificate {m : ℕ} (C : IPSInput m) : Prop :=
  zeroPlaceholderSubstitution C = 0 ∧ axiomSubstitution C = 1

/-- Semantic total degree counts source variables and all axiom placeholders together. -/
noncomputable def jointSemanticDegree {m : ℕ} (C : IPSInput m) : ℕ := C.totalDegree

/-- Shared-prefix arithmetic DAG for the degree-m upper-bound certificate.
Each prefix gate is reused by the next prefix gate and by its corresponding branch term. -/
structure PrefixCertificateDAG (m : ℕ) where
  prefixGate : Fin (m + 1) → IPSInput m
  accumulator : Fin (m + 1) → IPSInput m
  prefixZero : prefixGate 0 = 1
  prefixStep : ∀ i : Fin m,
    prefixGate i.succ = prefixGate i.castSucc *
      (1 + X (Sum.inl (SourceVar.y i)))
  accumulatorZero : accumulator 0 =
    X (Sum.inr AxiomTag.unitX) + X (Sum.inr AxiomTag.wideFallback)
  accumulatorStep : ∀ i : Fin m,
    accumulator i.succ = accumulator i.castSucc +
      X (Sum.inr (AxiomTag.starBranch i)) * prefixGate i.castSucc

noncomputable def PrefixCertificateDAG.output {m : ℕ} (dag : PrefixCertificateDAG m) : IPSInput m :=
  dag.accumulator (Fin.last m)

/-- Count the additions forming (1+yᵢ), the m prefix multiplications,
the m branch multiplications, the m accumulator additions, and the initial addition. -/
def PrefixCertificateDAG.gateCount {m : ℕ} (_dag : PrefixCertificateDAG m) : ℕ :=
  4 * m + 1

/-- Exact Open target: every IPS certificate has joint semantic degree at least m,
and a degree-m certificate is realized by the shared-prefix DAG. -/
noncomputable def exactStarDegreeStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∀ C : IPSInput m, isIPSCertificate C → m ≤ jointSemanticDegree C) ∧
    (∃ dag : PrefixCertificateDAG m,
      isIPSCertificate dag.output ∧
      jointSemanticDegree dag.output = m ∧
      dag.gateCount ≤ 4 * m + 2)

end P06StarDefinitions


