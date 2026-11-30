-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_comap_eq_57752d6a42a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:55:17.017146+00:00
-- url     : https://prove2.me/submissions/e6fb9740-4a26-4f40-ae73-0ce1c280f356

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Theorems.hex_e6.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_inv_mem_of_not_mem_locMax_b471dd9d5ba6
import Theorems.hex_37.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_locMax_of_not_mem_4a5952ea7053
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
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (A T : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] (hT : T ≤ locAlg A p)
    (hA : ∀ a ∈ A, a ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn T ((locMax A p).comap (Subalgebra.inclusion hT))) :
    IndefiniteRowSideFullHecke.Kleiman2.locIn T ((locMax A p).comap (Subalgebra.inclusion hT)) = IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by
  have : ((locMax A p).comap (Subalgebra.inclusion hT)).IsPrime := Ideal.comap_isPrime _ _
  apply le_antisymm
  · refine Subring.closure_le.mpr ?_
    rintro _ ⟨t, t', ht', rfl⟩
    obtain ⟨-, hinv⟩ := inv_mem_of_not_mem_locMax (z := Subalgebra.inclusion hT t') ht'
    rw [div_eq_mul_inv]
    exact (IndefiniteRowSideFullHecke.Kleiman2.locIn A p).mul_mem (hT t.2) hinv
  · refine Subring.closure_le.mpr ?_
    rintro _ ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    refine Subring.mul_mem _ (hA a a.2) ?_
    obtain ⟨t, t', ht', hbt⟩ := (mem_locIn_iff T _ b).mp (hA b b.2)
    have hb0 := coe_ne_zero_of_not_mem_ideal hb
    have ht'0 := coe_ne_zero_of_not_mem_ideal ht'
    have htt : (t : Ω) = b * t' := by rw [hbt]; field_simp
    have ht : t ∉ (locMax A p).comap (Subalgebra.inclusion hT) := by
      intro h
      have e : Subalgebra.inclusion hT t = (⟨b, le_locInV A p b.2⟩ : locAlg A p) * Subalgebra.inclusion hT t' :=
        Subtype.ext (by simp [htt])
      rw [Ideal.mem_comap, e] at h
      rcases (locMax_isPrime A p).mem_or_mem h with h | h
      · exact not_mem_locMax_of_not_mem hb h
      · exact ht' h
    rw [show ((b : Ω))⁻¹ = t' / t by rw [hbt, inv_div]]
    exact Subring.subset_closure ⟨t', t, ht, rfl⟩
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
