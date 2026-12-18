-- Prove2me | Definitions.hex_d3.hex_0c.Def_KidneyCore_RandomCompatibilityModel_Rh
-- name    : KidneyCore_RandomCompatibilityModel_Rh
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:37:21.927482+00:00
-- url     : https://prove2.me/theorems/d30cd55c-bec1-57f9-b378-e3fa522edd85
-- title:
--   The uniform connectivity event $R_h$
-- statement:
--   $R_h$ is the conjunction of: (R1) every two disjoint sufficiently large class sets for a random admissible transition contain a directed arc; (R2) every two such slot sets of an admissible two-pattern contain a directed 2-cycle; and (R3) for every fixed representative $(\theta_1,\theta_2,\theta_3)$ of a length-three pattern, every sufficiently large vertex-disjoint family of arcs $\theta_1\to\theta_2$ can be completed through every sufficiently large disjoint $\theta_3$-set. The event is taken relative to a representative system $R$ (one tuple per cyclic-rotation class), as in Appendix C.1. A pattern realization records disjoint copies and their slotwise supplied vertices.
-- source:
--   arXiv:2602.10725v2, Definition 10

import Definitions.hex_0a.hex_f4.Def_KidneyCore_AugmentedPattern

namespace KidneyCore

namespace RandomCompatibilityModel

variable {Org V Φ Ω : Type*} [MeasurableSpace Ω]

/-- A finite set of ordered pairs is vertex-disjoint. -/
def PairFamilyVertexDisjoint (P : Finset (V × V)) : Prop :=
  (∀ e ∈ P, e.1 ≠ e.2) ∧
  ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- The uniform event `R_h` of Definition 10 (PDF pp. 39–40), relative to a fixed representative
system `R` of the patterns. (R1) large class sets across an admissible random transition contain
an arc; (R2) large sets of two slot classes contain a directed 2-cycle (this condition is symmetric
in the two slots, so it is stated for both orders); (R3) for every representative length-three
pattern `(θ₁, θ₂, θ₃)`, a large family of disjoint arcs `θ₁ → θ₂` can be completed through every
large disjoint third-slot set. -/
def Rh [Fintype V] [DecidableEq V] (M : RandomCompatibilityModel Org V Φ Ω)
    (R : Set (AugmentedPattern M)) (ω : Ω) (h : ℕ) : Prop :=
  (∀ θ θ' (X Y : Finset V), θ'.kind = .utility → 0 < M.arcProb θ.group θ'.group →
      Disjoint X Y → h ≤ X.card → h ≤ Y.card →
      (∀ x ∈ X, M.classOf x = θ) → (∀ y ∈ Y, M.classOf y = θ') →
      ∃ x ∈ X, ∃ y ∈ Y, M.edge ω x y) ∧
  (∀ θ₁ θ₂ (X Y : Finset V), M.Admissible θ₁ θ₂ → M.Admissible θ₂ θ₁ →
      Disjoint X Y → h ≤ X.card → h ≤ Y.card →
      (∀ x ∈ X, M.classOf x = θ₁) → (∀ y ∈ Y, M.classOf y = θ₂) →
      ∃ x ∈ X, ∃ y ∈ Y, M.edge ω x y ∧ M.edge ω y x) ∧
  (∀ π ∈ R, ∀ hπ : π.length = 3, ∀ (P : Finset (V × V)) (Z : Finset V),
      PairFamilyVertexDisjoint P →
      (∀ e ∈ P, M.classOf e.1 = π.slot ⟨0, by omega⟩ ∧
        M.classOf e.2 = π.slot ⟨1, by omega⟩ ∧ M.edge ω e.1 e.2) →
      (∀ z ∈ Z, M.classOf z = π.slot ⟨2, by omega⟩) →
      (∀ e ∈ P, e.1 ∉ Z ∧ e.2 ∉ Z) → h ≤ P.card → h ≤ Z.card →
      ∃ e ∈ P, ∃ z ∈ Z, M.edge ω e.2 z ∧ M.edge ω z e.1)

end RandomCompatibilityModel

/-- A vertex-disjoint realization of copies of one pattern from prescribed, disjoint slot sets. -/
structure PatternRealization {Org V Φ Ω : Type*} [MeasurableSpace Ω]
    [Fintype V] [DecidableEq V] (M : RandomCompatibilityModel Org V Φ Ω)
    (ω : Ω) (π : AugmentedPattern M) (S : ∀ j : Fin π.length, Finset V) where
  count : ℕ
  vertex : Fin count → ∀ j : Fin π.length, V
  supplied : ∀ a j, vertex a j ∈ S j
  globally_injective :
    Function.Injective (fun x : Fin count × Fin π.length => vertex x.1 x.2)
  compatible :
    ∀ a j, M.edge ω (vertex a j)
      (vertex a (cyclicSucc (by rcases π.length_two_or_three with h | h <;> omega) j))

end KidneyCore


