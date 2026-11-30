-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_orbitSet_hyps_f5ab145f681a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:28:22.308987+00:00
-- url     : https://prove2.me/submissions/d7474146-ebb6-4019-904c-77a645aa083a

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Theorems.hex_b3.hex_45.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_h_unitary_679bf29f1a61
import Theorems.hex_98.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FiniteCovolume_lineIndex_mulVec_be5987de757d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
open NumberField Matrix MeasureTheory
open scoped ENNReal ComplexOrder TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
theorem _root_.solution (V : HermSpace E N) (L : Submodule (𝓞 E) (Fin N → E)) (v : Fin N → E)
    (hv : v ∈ L) (hv0 : v ≠ 0) (hvv : V.h v v = 0) :
    v ∈ orbitSet V L v ∧ orbitSet V L v ⊆ L ∧ (∀ u ∈ orbitSet V L v, u ≠ 0 ∧ V.h u u = 0) ∧
    (∀ g : unitaryGroup V, g ∈ stab V L → ∀ u ∈ orbitSet V L v,
      ((g : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ u ∈ orbitSet V L v) ∧
    (∃ C : ℕ, ∀ u ∈ orbitSet V L v, lineIndex L u ≤ C) := by
  refine ⟨⟨1, (stab V L).one_mem, by simp⟩, ?_, ?_, ?_, ⟨lineIndex L v, ?_⟩⟩
  · rintro _ ⟨g, hg, rfl⟩
    have : linO (g : GL (Fin N) E) v ∈ act (g : GL (Fin N) E) L := Submodule.mem_map_of_mem hv
    rwa [show act (g : GL (Fin N) E) L = L from hg] at this
  · rintro _ ⟨g, hg, rfl⟩
    refine ⟨fun h0 => hv0 ?_, by rw [h_unitary, hvv]⟩
    have := congrArg (fun u => (((g : GL (Fin N) E)⁻¹ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) *ᵥ u) h0
    simpa [Matrix.mulVec_mulVec] using this
  · rintro g hg _ ⟨g', hg', rfl⟩
    exact ⟨g * g', (stab V L).mul_mem hg hg', by simp [Matrix.mulVec_mulVec]⟩
  · rintro _ ⟨g, hg, rfl⟩
    rw [lineIndex_mulVec V L g hg]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FiniteCovolume
