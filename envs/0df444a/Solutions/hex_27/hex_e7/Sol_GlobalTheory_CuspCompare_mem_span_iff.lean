-- Prove2me | solution 1 for GlobalTheory.CuspCompare.mem_span_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:44:36.703814+00:00
-- url     : https://prove2.me/submissions/a7ea431a-ca7f-4c89-95b3-8710c3db5613

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
variable {E A : Type} [CommRing E] [CommRing A] (ι : E →+* A) {n r : ℕ}
  {C R : Matrix (Fin n) (Fin r) E} {B L : Matrix (Fin r) (Fin n) E}
namespace GlobalTheory.CuspCompare
theorem _root_.solution (C : Matrix (Fin n) (Fin r) E) (y : Fin n → A) :
    y ∈ Submodule.span A ((fun w : Fin n → E => fun i => ι (w i)) '' (Submodule.span E (Set.range C.col) : Set _)) ↔
      ∃ a, y = C.map ι *ᵥ a := by
  have key : Submodule.span A ((fun w : Fin n → E => fun i => ι (w i)) ''
      (Submodule.span E (Set.range C.col) : Set _)) = (C.map ι).mulVecLin.range := by
    apply le_antisymm
    · rw [Submodule.span_le, ← Matrix.range_mulVecLin]
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨ι ∘ a, funext fun i => (RingHom.map_mulVec ι C a i).symm⟩
    · rw [Matrix.range_mulVecLin]
      refine Submodule.span_mono ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨Cᵀ k, Submodule.subset_span ⟨k, rfl⟩, rfl⟩
  rw [key]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
end GlobalTheory.CuspCompare
