-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.CSize.nearCount_of_layers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:14:07.90513+00:00
-- url     : https://prove2.me/submissions/5cdb5b99-2f14-4364-b0b5-5b6b97b0226c

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_6a.hex_1a.Thm_Formalism_HermitianLatticeCounting_Final_NearFarVolumeBounds_layerCount
import Theorems.hex_0f.hex_ec.Thm_Formalism_HermitianLatticeCounting_Final_S7_fibreCount
import Theorems.hex_85.hex_ab.Thm_Formalism_MainNotions_BridgeLemma_card_infinite_places_le_degree
import Theorems.hex_de.hex_74.Thm_Formalism_MainNotions_LeviCoordinates_cn_la_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
namespace CSize
theorem _root_.solution {X : CData} (S : CSize X) {εN δ : ℝ} (hδ : 0 ≤ δ) (h : S.NearLayers εN δ) :
    S.NearCount εN δ := by
  refine ⟨h.1, fun J c x hx T hT => ?_⟩
  obtain ⟨hreg, e, β, π, h0, hr, hl⟩ := h.2 J c x hx
  set b : cn_Root c.length → ℝ := fun ρ =>
    (1 + 12 * δ / cn_la (S.tau J c x) ρ) ^ (cn_dim c.blocksFun (X.I.n - 2 * J) ρ * X.I.f) with hb
  have hb0 : ∀ ρ, 0 ≤ b ρ := fun ρ => by
    have := (cn_la_mem hreg ρ).1
    positivity
  set cc : ℕ → ℝ := fun i => if hi : i < Fintype.card (cn_Root c.length) then b (e ⟨i, hi⟩) else 1 with hcc
  have hcc0 : ∀ i, 0 ≤ cc i := fun i => by
    simp only [hcc]
    split_ifs
    · exact hb0 _
    · norm_num
  have key := Formalism.HermitianLatticeCounting.Final.S7.fibreCount X.I.GFset T (Fintype.card (cn_Root c.length)) β π cc hcc0 (fun y hy z hz => h0 y z (hT y hy) (hT z hz))
    (fun y hy z hz => hr y z (hT y hy) (hT z hz)) (fun i hi T' hT' ha hd => by
      obtain ⟨laM, hla, hc⟩ := hl ⟨i, hi⟩ T' (fun γ hγ => hT γ (hT' hγ)) ha hd
      have hpos := (cn_la_mem hreg (e ⟨i, hi⟩)).1
      have h1 := Formalism.HermitianLatticeCounting.Final.NearFarVolumeBounds.layerCount (InfinitePlace X.I.F) (cn_dim c.blocksFun (X.I.n - 2 * J) (e ⟨i, hi⟩)) δ
        (cn_la (S.tau J c x) (e ⟨i, hi⟩)) laM hδ hpos hla
      refine le_trans hc (le_trans h1 ?_)
      simp only [hcc, dif_pos hi, hb]
      refine pow_le_pow_right₀ ?_ (Nat.mul_le_mul_left _ (card_infinite_places_le_degree X.I))
      have : 0 ≤ 12 * δ / cn_la (S.tau J c x) (e ⟨i, hi⟩) := by positivity
      linarith)
  refine le_trans key (le_of_eq ?_)
  rw [Finset.prod_range]
  have : ∀ i : Fin (Fintype.card (cn_Root c.length)), cc i = b (e i) := fun i => by simp only [hcc, dif_pos i.2]
  rw [Finset.prod_congr rfl fun i _ => this i, Equiv.prod_comp e b]
  rfl
end CSize
end Formalism.MainNotions.LeviCoordinates
