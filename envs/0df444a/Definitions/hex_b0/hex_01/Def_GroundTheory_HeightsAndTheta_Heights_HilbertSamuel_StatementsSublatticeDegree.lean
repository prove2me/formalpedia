-- Prove2me | Definitions.hex_b0.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegree
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSublatticeDegree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:07:15.76141+00:00
-- url     : https://prove2.me/theorems/b00177fd-809b-4faf-b67f-96e72b62aa09
-- title:
--   Statements Sublattice Degree
-- statement:
--   Definitions and structural lemmas for Statements Sublattice Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsSublatticeDegree.lean

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
def SublatticeDegree.Statement : Prop :=
  ∀ (E E' : Type) [AddCommGroup E] [AddCommGroup E'] (R R' : ℕ) (φ : E →+ EuclideanSpace ℝ (Fin R))
    (φ' : E' →+ EuclideanSpace ℝ (Fin R')) [DiscreteTopology (imageLattice φ)] [IsZLattice ℝ (imageLattice φ)]
    [DiscreteTopology (imageLattice φ')] [IsZLattice ℝ (imageLattice φ')] (ψ : E' →+ E) (S : Set E) (C : ℝ),
    Function.Injective φ → Function.Injective φ' → Function.Injective ψ → (∀ x, ‖φ (ψ x)‖ ≤ ‖φ' x‖) →
    AddSubgroup.closure S = ⊤ → (∀ s ∈ S, ‖φ s‖ ≤ C) → 1 ≤ C →
    -Real.log (ZLattice.covolume (imageLattice φ')) ≤
      -Real.log (ZLattice.covolume (imageLattice φ)) + R * Real.log C
namespace SublatticeDegree
abbrev b1 : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
abbrev lat1 : Submodule ℤ (EuclideanSpace ℝ (Fin 1)) := Submodule.span ℤ (Set.range b1)
abbrev φ1 : lat1 →+ EuclideanSpace ℝ (Fin 1) := lat1.subtype.toAddMonoidHom
theorem imageLattice_φ1 : imageLattice φ1 = lat1 := by
  ext x
  change x ∈ φ1.range ↔ x ∈ lat1
  rw [AddMonoidHom.mem_range]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩
theorem isZLattice_of_eq {L L' : Submodule ℤ (EuclideanSpace ℝ (Fin 1))} (h : L = L') [DiscreteTopology L]
    [DiscreteTopology L'] [IsZLattice ℝ L'] : IsZLattice ℝ L := by
  subst h
  assumption
instance : DiscreteTopology (imageLattice φ1) := by
  rw [imageLattice_φ1]; infer_instance
instance : IsZLattice ℝ (imageLattice φ1) := isZLattice_of_eq imageLattice_φ1
def g1 : lat1 := ⟨b1 0, Submodule.subset_span ⟨0, rfl⟩⟩
end SublatticeDegree
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


