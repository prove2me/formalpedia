-- Prove2me | solution 1 for Formalism.MainNotions.LatticeGluingRadicals.d_gamma_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:52:06.583188+00:00
-- url     : https://prove2.me/submissions/530f0179-bf32-4a7f-a58e-badbb7f3ac1e

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Theorems.hex_5d.hex_f2.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_place_real
import Theorems.hex_1c.hex_03.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_chSh_nonneg
import Theorems.hex_41.hex_56.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_invSh_nonneg
import Theorems.hex_27.hex_2e.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_split
import Theorems.hex_92.hex_cc.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_norms
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_c7.Thm_Formalism_TwoAdicCyclotomicDecomposition_v4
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Λ : Formalism.MainNotions.S.UnitaryVolumeMass.Lt D} {T T' : ℕ}
namespace Formalism.MainNotions.LatticeGluingRadicals
theorem _root_.solution {F : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T} {F' F'' : Formalism.MainNotions.S.UnitaryVolumeMass.Fl D T'}
    {β : (hS D).V ≃ₗ[D.host.E] (hS D).V} (hT : 0 < T) (hT' : 0 < T')
    (h2' : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F') (h2'' : Formalism.MainNotions.S.UnitaryVolumeMass.Lem2 D Λ T T' F F'')
    (hβ : β ∈ Formalism.HermitianLatticesTheory.isom (hS D).hT) (hN : d_NormalsAgree Λ F F' F'' β)
    {a b c d : D.host.E} (G1 : d_IsGamma Λ F F' F'' β a b c d) (τ : D.host.E →+* ℂ) :
    (T' : ℝ) * ‖τ c‖ ^ 2 / T ≤
      (chSh T T' F F' τ * invSh T T' F F'' τ + invSh T T' F F' τ * chSh T T' F F'' τ) ^ 2 := by
  obtain ⟨y, hy, y', hy', h⟩ := h2'.2.2.1 1 0
  have h'' := G1 y hy y (hN.1 y hy) y' hy' (β y') (hN.2 y' hy') (by simp) (by simp) 1 0 h
  obtain ⟨hp, hq⟩ := d_norms hT h2' τ hy hy' h
  have e3 : nrm (hS D) τ (β y') = nrm (hS D) τ y' := by
    unfold nrm
    rw [hβ y' y']
  obtain ⟨a₁, c₁, a₂, c₂, -, ec, -, v2, -, v4, -, -⟩ :=
    d_split h2'' τ (hN.1 y hy) (hN.2 y' hy') h''
  rw [e3] at v4
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hTr' : (0 : ℝ) < T' := by exact_mod_cast hT'
  have hc : c = c₁ + c₂ := by rw [← ec]; ring
  have hle : ‖τ c‖ ≤ ‖τ c₁‖ + ‖τ c₂‖ := by
    rw [hc, map_add]
    exact norm_add_le _ _
  rw [← d_place_real T T' _ _ _ _ _ _ ‖τ c₁‖ ‖τ c₂‖ hTr hTr' (d_chSh_nonneg F F' τ)
    (d_invSh_nonneg F F' τ) (d_chSh_nonneg F F'' τ) (d_invSh_nonneg F F'' τ) (norm_nonneg _)
    (norm_nonneg _) hp hq v2 v4]
  have : ‖τ c‖ ^ 2 ≤ (‖τ c₁‖ + ‖τ c₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  gcongr
end Formalism.MainNotions.LatticeGluingRadicals
