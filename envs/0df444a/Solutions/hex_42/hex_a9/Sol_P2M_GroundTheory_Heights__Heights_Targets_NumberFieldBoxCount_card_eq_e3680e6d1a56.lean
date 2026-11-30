-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_card_eq_e3680e6d1a56
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:34:41.24813+00:00
-- url     : https://prove2.me/submissions/2cf94efe-5924-4811-884b-e304151acb17

import Mathlib
import Definitions.hex_8c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNumberFieldBoxCount
import Definitions.hex_49.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeImageZLattice
import Definitions.hex_f5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCovolumeRelIndex
import Definitions.hex_5f.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsEmbeddingSumPlaces
import Definitions.hex_c2.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsMixedBoxCount
import Definitions.hex_1a.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNumberFieldBoxCount
import Theorems.hex_99.hex_de.Thm_P2M_GroundTheory_Heights__Heights_Targets_NumberFieldBoxCount_forall_le_iff_54b5a0952eab
import Theorems.hex_3c.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Targets_mem_latticeImage_d25875acfea9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open GroundTheory.Heights₂.Heights.Targets.NumberFieldBoxCount
namespace GroundTheory.Heights₂.Heights.Targets.NumberFieldBoxCount
theorem _root_.solution {F : Type*} [Field F] [NumberField F] (ρ : (F →+* ℂ) → ℝ)
    (hρc : ∀ σ, ρ (ComplexEmbedding.conjugate σ) = ρ σ) (L : AddSubgroup F) :
    Nat.card {x : L // ∀ σ : F →+* ℂ, ‖σ (x : F)‖ ≤ ρ σ} =
      {y : mixedSpace F | y ∈ latticeImage F L ∧ ∀ w, normAtPlace w y ≤ ρ w.embedding}.ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun x => ⟨mixedEmbedding F x.1,
    (mem_latticeImage _ _).2 ⟨x.1, x.1.2, rfl⟩, (forall_le_iff ρ hρc _).1 x.2⟩) ⟨?_, ?_⟩
  · intro a b h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (mixedEmbedding_injective F h'))
  · rintro ⟨y, hy, hyb⟩
    obtain ⟨x, hx, rfl⟩ := (mem_latticeImage _ _).1 hy
    exact ⟨⟨⟨x, hx⟩, (forall_le_iff ρ hρc x).2 hyb⟩, rfl⟩
end GroundTheory.Heights₂.Heights.Targets.NumberFieldBoxCount
