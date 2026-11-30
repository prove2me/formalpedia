-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_locIn_38c9f18bec5e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:27.138346+00:00
-- url     : https://prove2.me/submissions/27ddfdd9-13a9-4fd4-ab8b-f36c777611a6

import Mathlib
import Definitions.hex_0e.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsFurtherSide
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_f9.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsPointOfSameModel
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134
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
theorem _root_.solution (A : Subalgebra S Ω) (p : Ideal A) [p.IsPrime] :
    letI := (toLocIn A p).toAlgebra
    IsLocalization.AtPrime (IndefiniteRowSideFullHecke.Kleiman2.locIn A p) p := by
  let _ := (toLocIn A p).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb' : b ∉ p := Ideal.mem_primeCompl_iff.mp hb
    refine IsUnit.of_mul_eq_one ⟨(b : Ω)⁻¹, mem_locIn.mpr ⟨1, b, hb', by simp⟩⟩ ?_
    apply Subtype.ext
    show (b : Ω) * (b : Ω)⁻¹ = 1
    exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem hb')
  · rintro ⟨u, hu⟩
    obtain ⟨a, b, hb, rfl⟩ := mem_locIn.mp hu
    refine ⟨(a, ⟨b, Ideal.mem_primeCompl_iff.mpr hb⟩), ?_⟩
    apply Subtype.ext
    show (a : Ω) / b * b = a
    exact div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)
  · intro x y h
    refine ⟨1, ?_⟩
    have h2 : ((algebraMap A (IndefiniteRowSideFullHecke.Kleiman2.locIn A p) x : IndefiniteRowSideFullHecke.Kleiman2.locIn A p) : Ω) =
        ((algebraMap A (IndefiniteRowSideFullHecke.Kleiman2.locIn A p) y : IndefiniteRowSideFullHecke.Kleiman2.locIn A p) : Ω) := by rw [h]
    have hxy : x = y := Subtype.ext h2
    rw [hxy]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
