-- Prove2me | solution 1 for PositivityTheory.RgHe3.harish_chandra_parameter_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T14:34:22.514007+00:00
-- url     : https://prove2.me/submissions/4315df6b-34b2-484e-ba81-650a22609c2f

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_92.hex_22.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_RhoEqRhoCAddRhoN
import Definitions.hex_b4.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_HalfSumRootsIntegrality_HarishChandraParameterHolds
import Theorems.hex_40.hex_68.Thm_PositivityTheory_RgHe3_HarishChandraParameter_abs_rhoC_le
import Theorems.hex_83.hex_1e.Thm_PositivityTheory_RgHe3_HarishChandraParameter_abs_rhoN_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
noncomputable section
open Finset
namespace PositivityTheory.RgHe3.HarishChandraParameter
open ReciprocityTheory.ChartRestriction.DS
end PositivityTheory.RgHe3.HarishChandraParameter
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgHe3.HarishChandraParameter
private theorem card_range_filter_lt_or_even_eq {n : ℕ} (ε : Fin n → Bool) (a : Fin n) :
    #{b : Fin n | a < b ∧ ε b = ε a} + #{b : Fin n | a < b ∧ ¬ ε b = ε a} +
    #{b : Fin n | b < a ∧ ε b = ε a} + #{b : Fin n | b < a ∧ ¬ ε b = ε a} + 1 = n := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := ({b : Fin n | a < b} : Finset (Fin n))) (p := fun b => ε b = ε a)
  have h2 := Finset.card_filter_add_card_filter_not
    (s := ({b : Fin n | b < a} : Finset (Fin n))) (p := fun b => ε b = ε a)
  simp only [Finset.filter_filter] at h1 h2
  rw [Finset.filter_lt_eq_Ioi, Fin.card_Ioi] at h1
  rw [Finset.filter_gt_eq_Iio, Fin.card_Iio] at h2
  have := a.isLt
  omega
private theorem exists_int_rhoC_sub_rhoN_sub_half' {n : ℕ} (ε : Fin n → Bool) (a : Fin n) :
    ∃ m : ℤ, rhoC ε a - rhoN ε a - ((n : ℝ) - 1) / 2 = m := by
  have hc := card_range_filter_lt_or_even_eq ε a
  refine ⟨-((#{b : Fin n | b < a ∧ ε b = ε a} : ℤ) + (#{b : Fin n | a < b ∧ ¬ ε b = ε a} : ℤ)), ?_⟩
  have hc' : ((#{b : Fin n | a < b ∧ ε b = ε a} : ℕ) : ℝ) + (#{b : Fin n | a < b ∧ ¬ ε b = ε a} : ℕ) +
      (#{b : Fin n | b < a ∧ ε b = ε a} : ℕ) + (#{b : Fin n | b < a ∧ ¬ ε b = ε a} : ℕ) + 1 = n := by
    exact_mod_cast hc
  unfold rhoC rhoN
  simp only [ne_eq]
  push_cast
  linarith
end PositivityTheory.RgHe3
end
end

set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.RgHe3.HarishChandraParameter
namespace PositivityTheory.RgHe3
theorem _root_.solution : HCOf := by
  intro n ε L h hL hh hgap
  have key : ∀ a b : Fin n, a < b →
      h ≤ (L - rhoN ε + rhoC ε) a - (L - rhoN ε + rhoC ε) b := by
    intro a b hab
    simp only [Pi.add_apply, Pi.sub_apply]
    have h1 := abs_le.1 (abs_rhoC_le ε a)
    have h2 := abs_le.1 (abs_rhoC_le ε b)
    have h3 := abs_le.1 (abs_rhoN_le ε a)
    have h4 := abs_le.1 (abs_rhoN_le ε b)
    have h5 := hgap a b hab
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  refine ⟨L - rhoN ε + rhoC ε, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a b hab
    have := key a b hab
    linarith
  · intro a
    obtain ⟨m1, hm1⟩ := hL a
    obtain ⟨m2, hm2⟩ := exists_int_rhoC_sub_rhoN_sub_half' ε a
    refine ⟨m1 + m2, ?_⟩
    simp only [Pi.add_apply, Pi.sub_apply]
    push_cast
    linarith
  · ext a
    simp only [lowK, Pi.add_apply, Pi.sub_apply]
    ring
  · intro a b hne
    rcases lt_trichotomy a b with hab | hab | hab
    · exact (key a b hab).trans (le_abs_self _)
    · exact absurd (congrArg ε hab) hne
    · rw [abs_sub_comm]
      exact (key b a hab).trans (le_abs_self _)
  · intro a
    simp only [Pi.add_apply, Pi.sub_apply]
    have h1 := abs_le.1 (abs_rhoC_le ε a)
    have h3 := abs_le.1 (abs_rhoN_le ε a)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
end PositivityTheory.RgHe3
