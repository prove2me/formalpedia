-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_GenericFibreScalars_full_3d61a6652de3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:06.378153+00:00
-- url     : https://prove2.me/submissions/b1be0875-d665-418f-8672-1eb39e520b5a

import Mathlib
import Definitions.hex_b5.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreRest
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_3b.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsScalarMulMemChartRingOver
import Theorems.hex_d2.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_scalar_mul_mem_chartRingOver_2f36d9c4865a
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ee.hex_04.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_oneBlock_eq_chartRing_6e2e5345f2b8
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
import Theorems.hex_30.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_locIn_6a2007de8134
import Theorems.hex_77.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_mem_locIn_990600416e06
import Theorems.hex_43.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_pairRing_of_mem_domRing_4714af52f631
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
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
namespace GenericFibreScalars
theorem _root_.solution : GenericFibreScalars.Statement := by
  intro S _ _ F _ _ Ω _ _ _ _ _ N N' x x' _ _ _ hsame i hi b hb
  set C : Subalgebra F Ω := chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => i) with hCdef
  have hbC : b ∈ C := by
    refine mem_of_forall_mem_locIn C fun m hm => ?_
    have := hm.isPrime
    have hCm : ∀ u ∈ C, u ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn C m := fun u hu =>
      (mem_locIn (A := C) (p := m)).mpr ⟨⟨u, hu⟩, 1, one_not_mem_of_prime hm.isPrime, by simp⟩
    have hpt : IndefiniteRowSideFullHecke.Kleiman2.locIn C m ∈ IndefiniteRowSideFullHecke.Kleiman2.modelPts F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) :=
      ⟨fun _ => i, fun _ => hi, m, hm.isPrime, rfl⟩
    rw [← hsame] at hpt
    obtain ⟨c', hc', p', hp', hz⟩ := hpt
    have := hp'
    have hj : x' (c' ()) ≠ 0 := hc' ()
    have hbP := mem_pairRing_of_mem_domRing (S := S) hj hi hb
    clear hb
    induction hbP using Algebra.adjoin_induction with
    | mem u hu =>
      rcases hu with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rw [hz]
        have ha : x' a / x' (c' ()) ∈ chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c' :=
          Algebra.subset_adjoin ⟨⟨(), a⟩, rfl⟩
        exact (mem_locIn (A := chartRingOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x') c') (p := p')).mpr
          ⟨⟨_, ha⟩, 1, one_not_mem_of_prime hp', by simp⟩
      · exact hCm _ (Algebra.subset_adjoin ⟨⟨(), a⟩, rfl⟩)
    | algebraMap r =>
      rw [IsScalarTower.algebraMap_apply S F Ω]
      exact hCm _ (Subalgebra.algebraMap_mem _ _)
    | add u v _ _ hu hv => exact add_mem hu hv
    | mul u v _ _ hu hv => exact mul_mem hu hv
  obtain ⟨s, hs, hsb⟩ := exists_scalar_mul_mem_chartRingOver (S := S) x (fun _ => i) hbC
  rw [chartRingOver_oneBlock_eq_chartRing x (fun _ => i) hi] at hsb
  exact ⟨s, hs, hsb⟩
end GenericFibreScalars
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
