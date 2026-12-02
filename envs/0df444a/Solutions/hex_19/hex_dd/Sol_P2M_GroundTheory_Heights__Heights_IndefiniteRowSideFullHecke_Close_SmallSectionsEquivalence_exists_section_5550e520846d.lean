-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_exists_section_5550e520846d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:32:20.606453+00:00
-- url     : https://prove2.me/submissions/de2389dd-f276-4200-981c-e2d290422bc6

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_37.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_AddBlockEquivSymmChartRingMap
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_56.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PChartLatSection
import Definitions.hex_da.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PSectionSmall
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_91.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_MemChartRingZOfMemChartRing
import Theorems.hex_2c.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_aeval_eq_eval__cast_a46c494a091b
import Theorems.hex_b0.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_aeval_mem_chartLat_4c0fddd78094
import Theorems.hex_09.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_mem_chartRingZ_of_mem_chartRing_81213b841cfe
import Theorems.hex_63.hex_14.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_SmallSectionsEquivalence_aeval_genericPt_7013a1d7e788
import Theorems.hex_0e.hex_57.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_mkF_eq_zero_iff_91580b64c057
import Theorems.hex_ad.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_ChartLatSection_proof_a1a554adc1f2
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_de.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_mkF_den_ne_zero_3d31e6ab25c8
import Theorems.hex_f4.hex_49.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_proof_2216872fd496


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ chartLat)
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSectionsEquivalence
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSectionsEquivalence
theorem _root_.solution (P : ArithVariety n) (D : Heights.AddBlockData P) (τ : ℕ)
    (F : MvPolynomial (Fin (D.size + 1)) ℤ) (hF : F.IsHomogeneous τ) :
    ∃ s : IntegralSection P (τ • D.deg), s.toFun = aeval D.elt F := by
  have hmem : aeval D.elt F ∈ chartLat (ι := blockIdx n) P.genericPt D.deg τ := by
    rw [aeval_eq_eval₂_cast]
    refine aeval_mem_chartLat P.genericPt D.deg D.elt ?_ hF
    intro c hc j
    have hlive : P.IsLive c := fun k hk ↦ hc k ((P.mkF_eq_zero_iff _).mpr hk)
    have h2 : D.elt j * ∏ k, P.genericPt ⟨k, c k⟩ ^ (-D.deg k) = D.elt j / P.chartPow c D.deg := by
      rw [div_eq_mul_inv, ArithVariety.chartPow, ← Finset.prod_inv_distrib]
      simp only [zpow_neg]
      rfl
    rw [h2]
    exact mem_chartRingZ_of_mem_chartRing P c (D.chart_mem c hlive j)
  obtain ⟨t, ht⟩ := (ChartLatSection.proof ι n P.FunField P.genericPt P D.deg τ _
    P.mCoordIdeal_genericPt.symm).mp hmem
  refine ⟨t, ?_⟩
  have hden := SectionSmall.mkF_den_ne_zero t
  have h := (ht t.num t.den t.numDeg t.denDeg t.num_isHomogeneous t.den_isHomogeneous
    (fun k ↦ by linarith [t.deg_eq k])).mpr
    (by rw [IntegralSection.toFun, div_mul_cancel₀ _ hden])
  rw [aeval_genericPt, aeval_genericPt] at h
  rw [IntegralSection.toFun, h, mul_div_cancel_right₀ _ hden]
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.SmallSectionsEquivalence
