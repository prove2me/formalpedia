-- Prove2me | Definitions.hex_21.hex_d6.Def_MetabelianCovers
-- name    : MetabelianCovers
-- status  : Definition
-- author  : @username
-- created : 2026-12-11T06:46:55.463433+00:00
-- url     : https://prove2.me/theorems/21d6af7a-0775-50de-a5a1-2024b2a9c808
-- title:
--   Quotient stages, stabilizer heights, and controlled labels
-- statement:
--   The quotient has increasing finitely generated stages with chosen subgroup codes and generators. At a point, the projected stabilizer at a stage is the intersection of that stage with the image of the point stabilizer. The module defines stabilizer heights from shortest bounded witness lists, controlled label sets, length bounds in both directions, and the tests used in the cover theorem.
-- source:
--   Hyperfiniteness of Borel actions of countable metabelian groups, supplied manuscript, December 11, 2026, SHA-256 57874532bb3baebb633302b9c9bb2a66fa75e867bc9d7c5650082c03001b2188, Sections 2 and 5

import Definitions.hex_7e.hex_86.Def_MetabelianCells
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false

namespace MetabelianHyperfinite

open scoped Pointwise

/-- The finitely generated stages of the abelian quotient, with a positive
integer code and a selected finite generating list for each stage subgroup. -/
structure QuotientStages (G : Type*) [Group G] (A : Subgroup G) [A.Normal] where
  stage : ℕ → Subgroup (G ⧸ A)
  increasing : Monotone stage
  exhaustive : ∀ q, ∃ n, q ∈ stage n
  finitelyGenerated : ∀ n, (stage n).FG
  code : (n : ℕ) → {P : Subgroup (G ⧸ A) // P ≤ stage n} → ℕ
  positiveCode : ∀ n P, 0 < code n P
  injectiveCode : ∀ n, Function.Injective (code n)
  generators : (n : ℕ) → {P : Subgroup (G ⧸ A) // P ≤ stage n} → List (G ⧸ A)
  generate : ∀ n P, Subgroup.closure {q | q ∈ generators n P} = P.val
  generatorsBottom : ∀ n, generators n ⟨⊥, bot_le⟩ = []

variable {G : Type*} [Group G] {A : Subgroup G} [A.Normal]
variable {X : Type*} [MulAction G X]

namespace QuotientStages

/-- The inverse image (G_n) of the quotient stage (Q_n). -/
def ambient (Q : QuotientStages G A) (n : ℕ) : Subgroup G :=
  (Q.stage n).comap (QuotientGroup.mk' A)

/-- The intersection of (Q_n) with the image of the entire point stabilizer. -/
def projectedStabilizer (Q : QuotientStages G A) (n : ℕ) (x : X) :
    {P : Subgroup (G ⧸ A) // P ≤ Q.stage n} :=
  ⟨Q.stage n ⊓ (MulAction.stabilizer G x).map (QuotientGroup.mk' A), inf_le_left⟩

/-- A list of lifts of the selected generators, all fixing the point and
belonging to the given label set and length ball. -/
def HasWitness (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) (W : Set G) (x : X) (b : ℕ) : Prop :=
  ∃ w : List G,
    w.map (QuotientGroup.mk' A) = Q.generators n (Q.projectedStabilizer n x) ∧
    ∀ g ∈ w, g ∈ W ∧ g • x = x ∧ L.len g ≤ b

/-- The stabilizer code and the least length bound admitting a witness list. -/
noncomputable def stabilizerHeight (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (n : ℕ) (x : X) : ℕ :=
  max (Q.code n (Q.projectedStabilizer n x))
    (sInf {b | Q.HasWitness L n Set.univ x b})

/-- The height used at stage (m), the maximum of the stabilizer heights from
levels (1) through (m). -/
noncomputable def height (Q : QuotientStages G A) (L : ProperIntegerLength G)
    (m : ℕ) (x : X) : ℕ :=
  (Finset.Icc 1 m).sup (fun n => Q.stabilizerHeight L n x)

end QuotientStages

/-- A controlled set is contained in the product of a finitely generated
subgroup of the abelian kernel and a finite subset of the ambient stage. -/
def Controlled (A H : Subgroup G) (C : Set G) : Prop :=
  ∃ D : Subgroup G, D ≤ A ∧ D.FG ∧
    ∃ F : Set G, F.Finite ∧ F ⊆ (H : Set G) ∧ C ⊆ (D : Set G) * F

/-- Each pair in the relation has a realizing label in each direction, with
length bounded by the same nondecreasing function of the starting height. -/
def HasBoundedLabels (L : ProperIntegerLength G) (h : X → ℕ) (C : Set G)
    (T : X → X → Prop) : Prop :=
  ∃ b : ℕ → ℕ, Monotone b ∧ ∀ ⦃x y⦄, T x y →
    (∃ g ∈ C, g • x = y ∧ L.len g ≤ b (h x)) ∧
    (∃ g ∈ C, g • y = x ∧ L.len g ≤ b (h y))

/-- A test is a reflexive symmetric Borel subrelation of the orbit relation. -/
def IsTest [MeasurableSpace X] (T : X → X → Prop) : Prop :=
  (∀ x, T x x) ∧ Symmetric T ∧ MeasurableSet {p : X × X | T p.1 p.2} ∧
    ∀ ⦃x y⦄, T x y → MulAction.orbitRel G X x y

end MetabelianHyperfinite


