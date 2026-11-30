-- Prove2me | solution 1 for Formalism.L2.DIV.lc_fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:34.933724+00:00
-- url     : https://prove2.me/submissions/9970af12-4a3a-4c7e-ba93-21418221fdc6

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_7b.hex_a7.Thm_Formalism_L2_DIV_lc_map_loc
import Theorems.hex_b9.hex_d9.Thm_Formalism_L2_DIV_lc_stab_loc
import Theorems.hex_f8.hex_cb.Thm_Formalism_L2_DIV_lc_frame_mem
import Theorems.hex_49.hex_42.Thm_Formalism_L2_DIV_lc_frGL_coe
import Theorems.hex_5a.hex_2f.Thm_Formalism_L2_DIV_lc_one_coe
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_8c.hex_c2.Thm_Formalism_UG_P_afsplit_mulVec_mem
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
namespace Formalism.L2.DIV
theorem _root_.solution (hc : CMData F E) (S : HSpace E) (L : Submodule (𝓞 E) (Fin S.rank → E))
    (β : GL (Fin S.rank) (E ⊗[F] Af F)) (hβ : IsFrame β L) (g : ℕ) (y : GL (Fin S.rank) (intAf F E))
    (hxl : frGL β y ∈ levelAfL hc.sig S.gram L)
    (hy : ∀ i j, ∃ t : intAf F E, (y : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)) i j -
      (1 : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)) i j = g • t) (v : HeightOneSpectrum (𝓞 F)) :
    InPrinc hc S v g L (bc (prV (E := E) v) (frGL β y)) := by
  have hlev : bc (prV (E := E) v) (frGL β y) ∈ levelVL hc.sig S.gram v L :=
    ⟨Formalism.UG.P.afsplit_bc_mem hc.sig S.gram v _ hxl.1, lc_stab_loc v L _ hxl.2⟩
  refine ⟨hlev, ?_⟩
  choose t ht using hy
  set M' : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F) := fun i j => ((t i j : intAf F E) : E ⊗[F] Af F) with hM'
  set N : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F) :=
    (β : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F)) * M' *
      ((β⁻¹ : GL (Fin S.rank) (E ⊗[F] Af F)) : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F)) with hN
  have hY : (y : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)).map (intAf F E).subtype = 1 + g • M' := by
    ext i j
    have h1 : (y : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)) i j =
        (1 : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)) i j + g • t i j := by
      rw [← ht i j]; ring
    show (((y : Matrix (Fin S.rank) (Fin S.rank) (intAf F E)) i j : intAf F E) : E ⊗[F] Af F) =
      (1 : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F)) i j + g • ((t i j : intAf F E) : E ⊗[F] Af F)
    rw [h1, ← lc_one_coe]
    simp
  have hx : ((frGL β y : GL (Fin S.rank) (E ⊗[F] Af F)) : Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F)) =
      1 + g • N := by
    rw [lc_frGL_coe, hY, mul_add, add_mul, mul_one, Units.mul_inv, hN, Matrix.mul_smul, Matrix.smul_mul]
  have hNL : ∀ u ∈ hatL (F := F) L, N *ᵥ u ∈ hatL (F := F) L := by
    intro u hu
    rw [hN, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    refine lc_frame_mem hβ _ ?_
    exact Formalism.UG.P.afsplit_mulVec_mem (intAf F E) M' (fun i j => (t i j).2) _ ((hβ u).1 hu)
  intro w hw
  refine ⟨N.map (prV (E := E) v) *ᵥ w, lc_map_loc v L N hNL w hw, ?_⟩
  have hxv : ((bc (prV (E := E) v) (frGL β y) : GL (Fin S.rank) (E ⊗[F] v.adicCompletion F)) :
      Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] v.adicCompletion F)) = 1 + g • N.map (prV (E := E) v) := by
    show (prV (E := E) v).mapMatrix ((frGL β y : GL (Fin S.rank) (E ⊗[F] Af F)) :
      Matrix (Fin S.rank) (Fin S.rank) (E ⊗[F] Af F)) = 1 + g • (prV (E := E) v).mapMatrix N
    rw [hx, map_add, map_one, map_nsmul]
  rw [hxv, Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left, Matrix.smul_mulVec, Nat.cast_smul_eq_nsmul]
end Formalism.L2.DIV
