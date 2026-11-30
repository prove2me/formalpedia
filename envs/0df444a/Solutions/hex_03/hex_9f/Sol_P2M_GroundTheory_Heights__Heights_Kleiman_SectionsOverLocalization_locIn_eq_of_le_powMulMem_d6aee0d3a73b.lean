-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_powMulMem_d6aee0d3a73b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:42.986014+00:00
-- url     : https://prove2.me/submissions/9d59cd4d-f6e5-4c5a-b4b3-598f1cf6ecd0

import Mathlib
import Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {A B : Subalgebra S Ω} (hAB : A ≤ B) {e : Ω} (he : e ∈ A)
    (hB : B ≤ powMulMem A e he) (P : Ideal B) (hP : P.IsPrime) (heP : (⟨e, hAB he⟩ : B) ∉ P) :
    IndefiniteRowSideFullHecke.Kleiman2.locIn B P = IndefiniteRowSideFullHecke.Kleiman2.locIn A (P.comap (Subalgebra.inclusion hAB)) := by
  have he0 : e ≠ 0 := by
    rintro rfl
    have h0 : (⟨0, hAB he⟩ : B) = 0 := rfl
    exact heP (h0 ▸ P.zero_mem)
  have hpow : ∀ M : ℕ, (⟨e, hAB he⟩ : B) ^ M ∉ P := fun M h => heP (hP.mem_of_pow_mem M h)
  apply le_antisymm
  · refine Subring.closure_le.mpr ?_
    rintro _ ⟨a, b, hb, rfl⟩
    obtain ⟨K, hK⟩ := hB a.2
    obtain ⟨K', hK'⟩ := hB b.2
    have ha' : e ^ (K + K') * a ∈ A := by
      rw [pow_add, mul_comm (e ^ K), mul_assoc]; exact A.mul_mem (A.pow_mem he _) hK
    have hb' : e ^ (K + K') * b ∈ A := by
      rw [pow_add, mul_assoc]; exact A.mul_mem (A.pow_mem he _) hK'
    refine Subring.subset_closure ⟨⟨_, ha'⟩, ⟨_, hb'⟩, ?_, ?_⟩
    · rw [Ideal.mem_comap]
      intro h
      have h' : (⟨e, hAB he⟩ : B) ^ (K + K') * b ∈ P := by
        convert h using 1
        apply Subtype.ext
        simp
      rcases hP.mem_or_mem h' with h1 | h1
      · exact hpow _ h1
      · exact hb h1
    · simp only
      rw [mul_div_mul_left _ _ (pow_ne_zero _ he0)]
  · refine Subring.closure_le.mpr ?_
    rintro _ ⟨a, b, hb, rfl⟩
    exact Subring.subset_closure ⟨Subalgebra.inclusion hAB a, Subalgebra.inclusion hAB b, hb, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
