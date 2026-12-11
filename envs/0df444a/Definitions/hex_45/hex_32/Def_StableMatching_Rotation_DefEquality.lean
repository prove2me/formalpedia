-- Prove2me | Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
-- name    : StableMatching_Rotation_DefEquality
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:58:31.024092+00:00
-- url     : https://prove2.me/theorems/4532829f-0afd-5cef-bfa2-b772313d44d8
-- title:
--   Exposed cycles and abstract rotations represent the same moves
-- statement:
--   Connects an exposed cycle to its elimination edge and abstract rotation, identifies its changed pairs, and proves existence of exposed representatives. The quotient by exposed-cycle equivalence maps bijectively to Rotation via equivRotation.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/DefEquality.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/DefEquality.lean#L8-L13, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/DefEquality.lean#L15-L18, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/DefEquality.lean#L20-L45, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/DefEquality.lean#L47-L55
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Irreducible
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

namespace ExposedRotation

/-- ExposedRotationからSMEdgeへの写像 -/
noncomputable def toSMEdge
    (ρ : ExposedRotation smp) : SMEdge smp where
  source := ρ.M
  target := ρ.eliminate
  covBy := ρ.covBy_eliminate

/-- ExposedRotationからRotationへの写像 -/
noncomputable def toRotation
    (ρ : ExposedRotation smp) : Rotation smp :=
  ρ.toSMEdge.toRotation

/-- IsChangedPairとIsRotationPairの関係 -/
@[simp]
theorem toSMEdge_isChangedPair_iff
    (ρ : ExposedRotation smp)
    (m : smp.Man)
    (w : smp.Woman) :
    ρ.toSMEdge.IsChangedPair m w ↔ IsRotationPair ρ m w := by
  constructor
  · rintro ⟨h₁, h₂⟩
    unfold IsRotationPair
    simp [toSMEdge] at h₁ h₂
    by_cases hm : ρ.ContainsMan m
    · obtain ⟨i, rfl⟩ := hm
      exists i
      simp
      simp [ρ.matched] at h₁
      exact h₁.symm
    .
      simp [ρ.eliminatedPartner_of_not_contains m hm] at h₂
      contradiction
  . rintro ⟨i, ⟨hm, hw⟩⟩
    simp [toSMEdge, SMEdge.IsChangedPair]
    simp [hm, hw, ρ.matched]
    intro h
    apply ρ.woman_injective at h
    exact cycleNext_ne_self ρ i h

/-- ExposedRotationの同値性がRotationの同値性を保つ -/
theorem equivalent_implies_toRotation_eq
    {ρ₁ ρ₂ : ExposedRotation smp}
    (h : ρ₁.Equivalent ρ₂) :
    ρ₁.toRotation = ρ₂.toRotation := by
  apply (SMEdge.toRotation_eq_iff (ρ₁.toSMEdge) (ρ₂.toSMEdge)).mpr
  intro m w
  simp
  exact h m w

/-- Rotationの同値性がExposedRotationの同値性を保つ -/
theorem toRotation_eq_implies_equivalent
    {ρ₁ ρ₂ : ExposedRotation smp}
    (h : ρ₁.toRotation = ρ₂.toRotation) :
    ρ₁.Equivalent ρ₂ := by
  intro m w
  have := (SMEdge.toRotation_eq_iff ρ₁.toSMEdge ρ₂.toSMEdge).mp h m w
  simpa using this

/-- SMEdgeからExposedRotationの存在 -/
theorem exists_exposedRotation
    (e : SMEdge smp) :
    ∃ ρ : ExposedRotation smp,
      ρ.M = e.source ∧
      ρ.eliminate = e.target := by
  obtain ⟨ρ, ⟨h_eq, h_le⟩ ⟩ := exists_exposedRotation_between e.source e.target e.lt
  exists ρ
  constructor
  · exact h_eq
  .
    apply le_antisymm h_le
    have elim_gt : e.source < ρ.eliminate := by
      rw [← h_eq]
      exact ρ.lt_eliminate
    have := e.covBy.2 elim_gt
    cases lt_or_eq_of_le h_le with
    | inl h_lt =>
      exfalso
      exact this h_lt
    | inr h_eq' => rw [h_eq']

end ExposedRotation

namespace ExposedRotationQuotient

/-- ExposedRotationの商空間からRotationへの写像 -/
noncomputable def toRotation :
    ExposedRotationQuotient smp → Rotation smp :=
  Quotient.lift
    ExposedRotation.toRotation
    (by
      intro ρ₁ ρ₂ h
      exact ExposedRotation.equivalent_implies_toRotation_eq h)

/-- ExposedRotationQuotientからRotationへの写像は単射 -/
theorem toRotation_injective :
    Function.Injective (ExposedRotationQuotient.toRotation (smp:=smp)) := by
  intro q₁ q₂
  apply (fun t => Quotient.inductionOn₂ q₁ q₂ t)
  intro ρ₁ ρ₂ h
  simp [ExposedRotationQuotient.toRotation] at h
  apply Quotient.sound
  exact ExposedRotation.toRotation_eq_implies_equivalent h

/-- ExposedRotationQuotientからRotationへの写像は全射 -/
theorem toRotation_surjective :
    Function.Surjective
      (ExposedRotationQuotient.toRotation (smp := smp)) := by
  intro r
  refine Quotient.inductionOn r ?_
  -- apply (fun t :  (∀ (a : SMEdge smp), ∃ a_1, toRotation a_1 = ⟦a⟧)=> Quotient.inductionOn r t)
  intro e

  obtain ⟨ρ, hM, hE⟩ := ExposedRotation.exists_exposedRotation e

  exists Quotient.mk (ExposedRotation.setoid smp) ρ
  simp [ExposedRotationQuotient.toRotation, ExposedRotation.toRotation, ExposedRotation.toSMEdge, hM, hE]
  apply Quotient.sound
  intro m w
  simp

/-- ExposedRotationQuotientからRotationへの写像は同型 -/
noncomputable def equivRotation :
    ExposedRotationQuotient smp ≃ Rotation smp :=
  Equiv.ofBijective
    (ExposedRotationQuotient.toRotation (smp := smp))
    ⟨
      ExposedRotationQuotient.toRotation_injective,
      ExposedRotationQuotient.toRotation_surjective
    ⟩

end ExposedRotationQuotient

end Rotation

end SMP

end StableMatching


