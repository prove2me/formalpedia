-- Prove2me | Definitions.hex_0a.hex_f4.Def_KidneyCore_AugmentedPattern
-- name    : KidneyCore_AugmentedPattern
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:34:06.861366+00:00
-- url     : https://prove2.me/theorems/0af44230-73fa-5b9b-a73e-e867bc41173b
-- title:
--   Augmented classes and admissible two- and three-cycle patterns
-- statement:
--   An augmented class is a pair consisting of a random-graph group and a utility-bearing/altruist flag. A length-two or length-three pattern is a cyclic list of augmented classes whose transitions are admissible: an arc either targets a dummy patient or has positive group probability. Patterns are counted up to cyclic rotation: a representative system contains exactly one rotation of every admissible tuple, and $P$ is its (finite) cardinality, as in Appendix C.1.
-- source:
--   arXiv:2602.10725v2, Augmented cycle pattern (Appendix C.1)

import Definitions.hex_8f.hex_40.Def_KidneyCore_RandomCompatibilityModel

namespace KidneyCore

/-- Whether an augmented class is utility-bearing or an existing altruist. -/
inductive VertexKind where
  | utility
  | altruist
  deriving DecidableEq

/-- A random-graph group together with the utility/altruist flag. -/
structure AugmentedClass (Φ : Type*) where
  group : Φ
  kind : VertexKind
  deriving DecidableEq

namespace RandomCompatibilityModel

variable {Org V Φ Ω : Type*} [MeasurableSpace Ω]

/-- The augmented class of an original vertex. -/
noncomputable def classOf (M : RandomCompatibilityModel Org V Φ Ω) (v : V) : AugmentedClass Φ := by
  classical
  exact ⟨M.group v, if M.utilityBearing v then .utility else .altruist⟩

/-- A class transition is admissible when its target is a dummy patient or its group probability
is positive. -/
def Admissible (M : RandomCompatibilityModel Org V Φ Ω)
    (a b : AugmentedClass Φ) : Prop :=
  b.kind = .altruist ∨ 0 < M.arcProb a.group b.group

end RandomCompatibilityModel

/-- An augmented cycle pattern of length two or three, with all cyclic transitions admissible. -/
structure AugmentedPattern {Org V Φ Ω : Type*} [MeasurableSpace Ω]
    (M : RandomCompatibilityModel Org V Φ Ω) where
  length : ℕ
  length_two_or_three : length = 2 ∨ length = 3
  slot : Fin length → AugmentedClass Φ
  admissible : ∀ j, M.Admissible (slot j) (slot (cyclicSucc (by omega) j))

namespace AugmentedPattern

variable {Org V Φ Ω : Type*} [MeasurableSpace Ω] {M : RandomCompatibilityModel Org V Φ Ω}

/-- Rotate a pattern cyclically by one slot. -/
def rotate (π : AugmentedPattern M) : AugmentedPattern M where
  length := π.length
  length_two_or_three := π.length_two_or_three
  slot := fun j => π.slot (cyclicSucc (by rcases π.length_two_or_three with h | h <;> omega) j)
  admissible := fun j => π.admissible _

/-- `ρ` is a cyclic rotation of `π`: the two tuples represent the same pattern. -/
def IsRotationOf (ρ π : AugmentedPattern M) : Prop :=
  ∃ n : ℕ, ρ = rotate^[n] π

end AugmentedPattern

/-- A system of fixed representatives, one tuple from each cyclic-rotation class of admissible
tuples (the paper's set `𝒫`, Appendix C.1: "for each pattern, fix one representative"). -/
def IsPatternRepresentatives {Org V Φ Ω : Type*} [MeasurableSpace Ω]
    (M : RandomCompatibilityModel Org V Φ Ω) (R : Set (AugmentedPattern M)) : Prop :=
  ∀ π : AugmentedPattern M, ∃! ρ : AugmentedPattern M, ρ ∈ R ∧ ρ.IsRotationOf π

/-- `P = |𝒫|`, the number of augmented cycle patterns counted up to cyclic rotation, given by a
finite representative system. -/
def IsAugmentedPatternCount {Org V Φ Ω : Type*} [MeasurableSpace Ω]
    (M : RandomCompatibilityModel Org V Φ Ω) (P : ℕ) : Prop :=
  ∃ R : Set (AugmentedPattern M), IsPatternRepresentatives M R ∧ R.encard = P

end KidneyCore


