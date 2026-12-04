-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas.blkX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:43:37.55697+00:00
-- url     : https://prove2.me/submissions/8f9f3943-21c7-4820-98a2-6c491b14984f

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_78.hex_2f.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_CoefficientProductHolds
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Definitions.hex_9b.hex_43.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_HighestVectorFullHolds
import Definitions.hex_9b.hex_eb.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ProdItePow
import Theorems.hex_9b.hex_68.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_blk_even
import Theorems.hex_4b.hex_29.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_blk_odd
import Theorems.hex_19.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_z_even
import Theorems.hex_23.hex_ca.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_z_odd
import Theorems.hex_31.hex_db.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_mulC_diag
import Theorems.hex_82.hex_2f.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_p_ne
import Theorems.hex_c5.hex_2a.Thm_Formalism_L2_PairingIndexBounds_Ent_MiddleFrameLemmas_Dg_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_69.hex_b7.Thm_Formalism_L2_PairingIndexBounds_Ent_szT_le
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [CharZero Kc]
namespace Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
theorem _root_.solution (hS : XShape) (j : ℕ) (b : BX X) (i0 : X.Pl → ℕ)
    (I : ∀ k : Fin (cX X j b), Fin (szT X j b k) → Fin (NJ X (j + 1))) (hI : ∀ k, Function.Injective (I k)) :
    ∃ (J : Fin (cX X j b) → ℕ → Fin (NJ X (j + 1))) (ε : Kc), (ε = 1 ∨ ε = -1) ∧
      ∀ (Γ Γi : Matrix (Fin (NJ X j)) (Fin (NJ X j)) Kc) (Γ' Γ'i : Matrix (Fin (NJ X (j + 1))) (Fin (NJ X (j + 1))) Kc),
        Γ * Γi = 1 → Γ' * Γ'i = 1 → ∀ (d0 : Matrix (Fin (NJ X j)) (Fin (NJ X (j + 1))) Kc) (y : Fin (NJ X j) → ℕ → Kc),
        fockR (tgtN X Kc j b (mulC ((if IsOddPos b.2 then Γi else Γ.transpose).transpose * d0 *
              (if IsOddPos b.2 then Γ'.transpose else Γ'i)).transpose (xT X j b Γ Γi y)))
            (rowAct Kc (Γ' * DgX X Kc j i0 b.1).transpose (bideterminant Kc (szT X j b) (szT_le X j b) I)) =
          ε * (if IsOddPos b.2 then (Γ' * DgX X Kc j i0 b.1).det ^ (cX X j b)
              else (p : Kc) ^ (-((∑ k : Fin (cX X j b), min (X.colHt b.1 (j + 1) b.2 k.val) (i0 b.1) : ℕ) : ℤ))) *
            cN Kc (nuT X j b) *
            ∏ k : Fin (cX X j b), ((p : Kc) ^ (if IsOddPos b.2 then
                ((Finset.range (X.colHt b.1 (j + 1) b.2 k.val)).filter fun i' => (J k i').val < i0 b.1).card
              else min (X.colHt b.1 (j + 1) b.2 k.val) (i0 b.1) -
                ((Finset.range (X.colHt b.1 (j + 1) b.2 k.val)).filter fun i' => (J k i').val < i0 b.1).card) *
              (Matrix.of fun i i' : Fin (X.colHt b.1 (j + 1) b.2 k.val) => mulC d0.transpose y (J k i'.val) i.val).det) := by
  obtain ⟨_, _, hanti, hle, _, hcol, _⟩ := hS p X j b
  by_cases ho : IsOddPos b.2
  · obtain ⟨J, ε, hε, H⟩ := blk_odd Kc (p : Kc) (NJ X (j + 1)) (NJ_pos X (j + 1)) (muX X j (NJ X (j + 1)) b) (hanti _)
      (cX X j b) (hle _) (X.colHt b.1 (j + 1) b.2) hcol (i0 b.1) (szT X j b) (szT_le X j b)
      (by funext k; unfold szT; rw [if_pos ho]) I hI
    refine ⟨J, ε, hε, fun Γ Γi Γ' Γ'i h1 h2 d0 y => ?_⟩
    have h3 : (Γ' * DgX X Kc j i0 b.1) *
        (Matrix.diagonal (fun a : Fin (NJ X (j + 1)) => if a.val < i0 b.1 then (p : Kc) else 1) * Γ'i) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (DgX X Kc j i0 b.1), Dg_mul, Matrix.one_mul, h2]
    have h4 := H _ _ h3 (mulC (Γi.transpose * d0 * Γ'.transpose).transpose (mulC Γ y)) (mulC d0.transpose y)
      (by rw [z_odd Γ Γi Γ' Γ'i _ (mul_eq_one_comm.1 h1) (mul_eq_one_comm.1 h2), mulC_diag])
    unfold tgtN nuT xT
    simp only [if_pos ho]
    exact h4
  · obtain ⟨J, H⟩ := blk_even Kc (p : Kc) (p_ne Kc) (NJ X (j + 1)) (NJ_pos X (j + 1)) (muX X j (NJ X (j + 1)) b) (hanti _)
      (cX X j b) (hle _) (X.colHt b.1 (j + 1) b.2) hcol (i0 b.1) (szT X j b) (szT_le X j b)
      (by funext k; unfold szT; rw [if_neg ho]) I hI
    refine ⟨J, 1, Or.inl rfl, fun Γ Γi Γ' Γ'i h1 h2 d0 y => ?_⟩
    have h4 := H (Γ' * DgX X Kc j i0 b.1) (mulC (Γ.transpose.transpose * d0 * Γ'i).transpose (mulC Γi.transpose y))
      (mulC d0.transpose y)
      (by
        rw [z_even Γ Γi Γ' Γ'i _ (mul_eq_one_comm.1 h1) (mul_eq_one_comm.1 h2) (by unfold DgX; exact Matrix.diagonal_transpose _)]
        unfold DgX
        rw [mulC_diag])
    unfold tgtN nuT xT
    simp only [if_neg ho, one_mul]
    exact h4
end Formalism.L2.PairingIndexBounds.Ent.MiddleFrameLemmas
