-- Prove2me | solution 1 for PositivityTheory.Rg.Bc.ArchbcB.B.M4.iw_lo_contract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:07.370234+00:00
-- url     : https://prove2.me/submissions/eb01fb11-864c-430b-a5ac-5b91c08a8e8e

import Mathlib
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SimpleTwistedTraceFormulaStable
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_af.hex_fe.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_CosetMap
import Definitions.hex_cf.hex_de.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_OneCoset
import Definitions.hex_70.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsValueSubset
import Definitions.hex_af.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlCasselmanDatum
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_2c.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_HilbertNinetyNorms_IwFacts
import Theorems.hex_63.hex_6e.Thm_PositivityTheory_Rg_Bc_ArchbcB_B_M4_iw_entry_le
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_9d.hex_76.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_mem_tor_of_offDiag
import Theorems.hex_9a.hex_b8.Thm_GlobalTheory_CompanionTheory_LbElem_ConjMonomial_tor_offDiag
import Theorems.hex_fa.hex_42.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mem_Nlo_of
import Theorems.hex_9f.hex_95.Thm_GlobalTheory_CompanionTheory_LbElem_IwahoriLDU_mem_Nup_of
import Theorems.hex_50.hex_61.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_diag_ne_zero
import Theorems.hex_eb.hex_02.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_exists_contract
import Theorems.hex_ff.hex_6f.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_exists_value_subset
import Theorems.hex_c7.hex_1c.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_levi_comm
import Theorems.hex_81.hex_97.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_lo_entries
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_ratio_lt_one
import Theorems.hex_ca.hex_24.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_sub_one_le
import Theorems.hex_19.hex_4b.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_torEmb_diag
import Theorems.hex_cd.hex_d4.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_up_entries
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_CompanionTheory_LbElem_JPredDom_val_inv_diag
import Theorems.hex_82.hex_be.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_diag_ne_zero_of_offDiag
import Theorems.hex_3d.hex_00.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_nlo_entries
import Theorems.hex_d1.hex_d3.Thm_GlobalTheory_CompanionTheory_LbElem_MonomialInJ_nup_entries
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_77.hex_fc.Thm_GlobalTheory_FockBasisMatrix_diag_ne_zero
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_JR_WeilProd_TensorTest_map_zero
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc Matrix
open GlobalTheory.CompanionTheory.LbElem.JPredDom (torEmb_diag up_entries lo_entries ratio_lt_one exists_contract exists_value_subset
  sub_one_le levi_comm val_inv_diag)
open GlobalTheory.CompanionTheory.LbElem.MonomialInJ (nup_entries nlo_entries diag_ne_zero_of_offDiag)
open GlobalTheory.CompanionTheory.LbElem.ConjMonomial (tor_offDiag mem_tor_of_offDiag)
open GlobalTheory.CompanionTheory.LbElem.IwahoriLDU (mem_Nup_of mem_Nlo_of)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Bc PositivityTheory.Rg.Bc.ArchbcB PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Bc.ArchbcB.B.M4
theorem _root_.solution {n : ℕ} {t : GL (Fin n) k} {d : Fin n → k}
    (ht : (t : Matrix (Fin n) (Fin n) k) = Matrix.diagonal d)
    (hinc : ∀ i j : Fin n, i < j → valuation k (d i) < valuation k (d j))
    {U : Set (GL (Fin n) k)} (hU : IsOpen U) (h1 : (1 : GL (Fin n) k) ∈ U) :
    ∃ r : ℕ, ∀ m ∈ KNl k n (iwahori k (Fin n)) (ones n) (sum_ones n), (t ^ r)⁻¹ * m * t ^ r ∈ U := by
  obtain ⟨γ, hγ, hsub⟩ := exists_value_subset hU h1
  obtain ⟨r, hr⟩ := exists_contract (GlobalTheory.CompanionTheory.LbElem.JPredDom.diag_ne_zero ht) hinc hγ
  refine ⟨r, fun m hm => hsub _ ?_⟩
  obtain ⟨h0, h1'⟩ := nlo_entries hm.2
  obtain ⟨e0, e1, e2⟩ := lo_entries ht h0 h1' r
  refine sub_one_le e1 fun i j hij => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · rw [e0 i j h, map_zero]
    exact zero_le'
  · rw [e2]
    exact (mul_le_of_le_one_right' (iw_entry_le hm.1 i j)).trans (hr j i h).le
end PositivityTheory.Rg.Bc.ArchbcB.B.M4
