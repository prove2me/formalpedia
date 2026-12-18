-- Prove2me | Definitions.hex_cf.hex_c6.Def_DistPrefMarket_IndexPreference
-- name    : DistPrefMarket_IndexPreference
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:22.07649+00:00
-- url     : https://prove2.me/theorems/cfc6ff00-dc93-5d8a-8eba-8edf9ea0e65b
-- title:
--   Score, matroid-rank, floors-and-ceilings, and q-ordinally concave preferences
-- statement:
--   The application layer defines descending score profiles with ties, index and incomplete pointwise preferences, matroid-rank preferences, exactly-one-trait counts, hard feasibility, the graded error of equation (1), the floors-and-ceilings preference for every $\eta\ge0$, trait compositions, and Definition 5's fixed-cardinality q-ordinal concavity with all three alternatives.
--
--   **Formalization Note** A sorted profile is characterized without a tie-break by its decreasing coordinates and all upper-tail counts. Since the paper specifies application preferences only on $q$-cohorts, each relation is extended off that domain by equality; this affects none of the structural properties or induced choices.
--
--   Differences from the source:
--   - encoding: sorted score vectors are identified by decreasing order plus equality of every upper-tail count.
--   - encoding: preferences specified only on q-sets are extended by equality off the q-set domain.
-- source:
--   Echenique, Mekonnen and Yenmez, arXiv:2602.08035v3, pp. 24–26 and 31–35

import Mathlib
import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel
import Definitions.hex_35.hex_76.Def_DistPrefMarket_FiniteMatroid

namespace DistPrefMarket

variable {Student Trait : Type*} [Fintype Student] [DecidableEq Student]
  [Fintype Trait] [DecidableEq Trait]

/-- A descending score profile of a `q`-cohort. Equality of upper-tail counts at every real
cutoff records exactly the multiset of scores, so ties are retained and no tie-break or
injectivity assumption is introduced. -/
def IsSortedScoreProfile (q : ℕ) (f : Student → ℝ) (A : Finset Student)
    (v : Fin q → ℝ) : Prop :=
  A.card = q ∧
    (∀ i j, i.val < j.val → v j ≤ v i) ∧
    ∀ x : ℝ,
      (A.filter (fun s => x ≤ f s)).card =
        (Finset.univ.filter (fun i : Fin q => x ≤ v i)).card

def StrictlyIncreasingEachCoordinate {q : ℕ} (Ψ : (Fin q → ℝ) → ℝ) : Prop :=
  ∀ v i a, v i < a → Ψ v < Ψ (Function.update v i a)

/-- The index distributional preference on `q`-sets. On other cardinalities it is extended
only by equality; those comparisons never affect the paper's structural properties. -/
def IndexPreference (q : ℕ) (f : Student → ℝ) (Ψ : (Fin q → ℝ) → ℝ)
    (A B : Finset Student) : Prop :=
  if A.card = q ∧ B.card = q then
    ∃ v w, IsSortedScoreProfile q f A v ∧ IsSortedScoreProfile q f B w ∧ Ψ w ≤ Ψ v
  else A = B

/-- The incomplete pointwise preference on descending score profiles. -/
def PointwisePreference (q : ℕ) (f : Student → ℝ) (A B : Finset Student) : Prop :=
  if A.card = q ∧ B.card = q then
    ∃ v w, IsSortedScoreProfile q f A v ∧ IsSortedScoreProfile q f B w ∧
      ∀ i, w i ≤ v i
  else A = B

/-- The matroid-rank distributional preference on `q`-cohorts. -/
def MatroidalPreference (q : ℕ) (N : FiniteMatroid Student)
    (A B : Finset Student) : Prop :=
  if A.card = q ∧ B.card = q then matroidRank N B ≤ matroidRank N A else A = B

/-- The number of students of trait `k`; the function `τ : Student → Trait` encodes the
paper's assumption that every student has exactly one trait. -/
def traitCount (τ : Student → Trait) (A : Finset Student) (k : Trait) : ℕ :=
  (A.filter (fun s => τ s = k)).card

def ValidBounds (L U : Trait → ℕ) : Prop := ∀ k, L k ≤ U k

def FloorsCeilingsFeasible (τ : Student → Trait) (L U : Trait → ℕ)
    (A : Finset Student) : Prop :=
  ∀ k, L k ≤ traitCount τ A k ∧ traitCount τ A k ≤ U k

/-- The hard feasible/infeasible (dichotomous) preference. -/
def DichotomousPreference (q : ℕ) (τ : Student → Trait) (L U : Trait → ℕ)
    (A B : Finset Student) : Prop :=
  if A.card = q ∧ B.card = q then
    FloorsCeilingsFeasible τ L U A ∨ ¬ FloorsCeilingsFeasible τ L U B
  else A = B

/-- Equation (1). The guarded real-valued differences avoid truncated natural subtraction;
the definition includes the source's `η = 0` boundary. -/
def floorsCeilingsError (η : ℝ) (L U : Trait → ℕ) (k : Trait) (n : ℕ) : ℝ :=
  if n < L k then -η * ((L k : ℝ) - n)
  else if n ≤ U k then 0
  else -((n : ℝ) - U k)

def totalFloorsCeilingsError (η : ℝ) (τ : Student → Trait) (L U : Trait → ℕ)
    (A : Finset Student) : ℝ :=
  ∑ k, floorsCeilingsError η L U k (traitCount τ A k)

/-- The graded floors-and-ceilings distributional preference. -/
def FloorsCeilingsPreference (q : ℕ) (η : ℝ) (τ : Student → Trait)
    (L U : Trait → ℕ) (A B : Finset Student) : Prop :=
  if A.card = q ∧ B.card = q then
    totalFloorsCeilingsError η τ L U B ≤ totalFloorsCeilingsError η τ L U A
  else A = B

def IsQComposition (q : ℕ) (x : Trait → ℕ) : Prop := ∑ k, x k = q

def moveComposition (x : Trait → ℕ) (k k' : Trait) : Trait → ℕ :=
  Function.update (Function.update x k (x k - 1)) k' (x k' + 1)

/-- Definition 5: fixed-cardinality q-ordinal concavity, including the two strict alternatives
and the simultaneous-equality alternative. -/
def QOrdinalConcave (q : ℕ) (Φ : (Trait → ℕ) → ℝ) : Prop :=
  ∀ x y, IsQComposition q x → IsQComposition q y →
    ∀ k, y k < x k →
      ∃ k', x k' < y k' ∧
        (Φ x < Φ (moveComposition x k k') ∨
         Φ y < Φ (moveComposition y k' k) ∨
         (Φ (moveComposition x k k') = Φ x ∧
          Φ (moveComposition y k' k) = Φ y))

def traitComposition (τ : Student → Trait) (A : Finset Student) : Trait → ℕ :=
  fun k => traitCount τ A k

def ValueInducedPreference (q : ℕ) (τ : Student → Trait) (Φ : (Trait → ℕ) → ℝ)
    (A B : Finset Student) : Prop :=
  if A.card = q ∧ B.card = q then Φ (traitComposition τ B) ≤ Φ (traitComposition τ A)
  else A = B

end DistPrefMarket


