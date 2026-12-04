-- Prove2me | solution 1 for Formalism.IndefR.Fin.HCount.irreducible_of_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:28:54.61074+00:00
-- url     : https://prove2.me/submissions/9ac3a5c2-b125-4134-a33a-abd5cbcdc4e2

import Mathlib
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_47.hex_92.Def_Formalism_SatakeDualWeyl_StatementE
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_75.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ExistsSmulOfMapResidueEqZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Matrix Module
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.HCount
variable {L : Type} [Field L] (O : Subring L)
open IsDedekindDomain NumberField
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace Formalism.IndefR.Fin.HCount
theorem _root_.solution (x : ↥(Formalism.UG.Ov F v)) (hx : Formalism.UG.IsUnifV F v (x : v.adicCompletion F)) :
    Irreducible x := by
  have hle : ∀ y : ↥(Formalism.UG.Ov F v), Valued.v (y : v.adicCompletion F) ≤ 1 := fun y => y.2
  have hunit : ∀ y : ↥(Formalism.UG.Ov F v), Valued.v (y : v.adicCompletion F) = 1 → IsUnit y := by
    intro y hy
    have hy0 : (y : v.adicCompletion F) ≠ 0 := by
      intro h; rw [h, map_zero] at hy; exact zero_ne_one hy
    have hmem : (y : v.adicCompletion F)⁻¹ ∈ Formalism.UG.Ov F v := by
      show Valued.v ((y : v.adicCompletion F)⁻¹) ≤ 1
      rw [map_inv₀, hy, inv_one]
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext (by simp [hy0])⟩
  have hval_unit : ∀ y : ↥(Formalism.UG.Ov F v), IsUnit y → Valued.v (y : v.adicCompletion F) = 1 := by
    intro y hy
    obtain ⟨z, hz⟩ := hy.exists_right_inv
    have h1 := congrArg (fun w : ↥(Formalism.UG.Ov F v) => Valued.v (w : v.adicCompletion F)) hz
    simp only [Subring.coe_mul, map_mul, Subring.coe_one, map_one] at h1
    have := hle y; have := hle z
    by_contra hne
    have hlt : Valued.v (y : v.adicCompletion F) < 1 := lt_of_le_of_ne (hle y) hne
    have : Valued.v (y : v.adicCompletion F) * Valued.v (z : v.adicCompletion F) < 1 :=
      mul_lt_one_of_lt_of_le hlt (hle z)
    rw [h1] at this; exact lt_irrefl _ this
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := hval_unit x hu
    rw [hx] at this
    exact absurd this (by decide)
  · by_contra hcon
    push Not at hcon
    have ha : Valued.v (a : v.adicCompletion F) < 1 := lt_of_le_of_ne (hle a) (fun h => hcon.1 (hunit a h))
    have hb : Valued.v (b : v.adicCompletion F) < 1 := lt_of_le_of_ne (hle b) (fun h => hcon.2 (hunit b h))
    have hprod : Valued.v (a : v.adicCompletion F) * Valued.v (b : v.adicCompletion F) =
        ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
      rw [← map_mul, ← Subring.coe_mul, ← hab]; exact hx
    have ha0 : Valued.v (a : v.adicCompletion F) ≠ 0 := by
      intro h; rw [h, zero_mul] at hprod; exact WithZero.zero_ne_coe hprod
    have hb0 : Valued.v (b : v.adicCompletion F) ≠ 0 := by
      intro h; rw [h, mul_zero] at hprod; exact WithZero.zero_ne_coe hprod
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.1 ha0
    obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.1 hb0
    rw [← hm] at ha hprod; rw [← hn] at hb hprod
    rw [← WithZero.coe_mul, WithZero.coe_inj] at hprod
    rw [← WithZero.coe_one, WithZero.coe_lt_coe] at ha hb
    have h1 : Multiplicative.toAdd m < 0 := ha
    have h2 : Multiplicative.toAdd n < 0 := hb
    have h3 : Multiplicative.toAdd m + Multiplicative.toAdd n = -1 := by
      rw [← toAdd_mul, hprod]; rfl
    omega
end Formalism.IndefR.Fin.HCount
