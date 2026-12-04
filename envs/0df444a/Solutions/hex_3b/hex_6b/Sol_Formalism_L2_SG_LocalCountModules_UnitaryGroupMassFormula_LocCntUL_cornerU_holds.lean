-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.cornerU_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:31:52.257181+00:00
-- url     : https://prove2.me/submissions/b20900e4-2a84-4926-88fb-b45699751abe

import Definitions.hex_ac.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_DetEqEllUB
import Definitions.hex_32.hex_67.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_CornerU
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_38.hex_2b.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_det_schur
import Theorems.hex_90.hex_8a.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_head_map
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open scoped Matrix
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
theorem _root_.solution (M : Model F E) (r : ℕ) : CornerU M r := by
  intro Z₁ Zh₂ Y₁ Y₂ be₁ be₂ al₁ al₂ hY hb hdet hφ
  obtain ⟨⟨φ, hφb, hφl⟩⟩ := hφ
  have hsub₁ : (Z₁.Z.map M.R.subtype).submatrix Fin.castSucc Fin.castSucc = Y₁.Z.map M.R.subtype :=
    head_map (fun a b => (hY a b).1)
  have hsub₂ : Zh₂.submatrix Fin.castSucc Fin.castSucc = Y₂.Z.map M.R.subtype := by
    ext a b
    simp [(hY a b).2]
  have hu₁ : IsUnit (Y₁.Z.map M.R.subtype).det := Y₁.unit
  have hu₂ : IsUnit (Y₂.Z.map M.R.subtype).det := Y₂.unit
  have h1 : (Z₁.Z.map M.R.subtype).det =
      (Y₁.Z.map M.R.subtype).det * ((Z₁.Z (Fin.last r) (Fin.last r) : E) - lamE Y₁ al₁ be₁) := by
    rw [det_schur _ (by rw [hsub₁]; exact hu₁), hsub₁, lamE_apply]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    have hv : (fun j : Fin r => (Z₁.Z.map M.R.subtype) j.castSucc (Fin.last r)) = fun j => ((be₁ j : M.R) : E) := by
      funext j
      simp [(hb j).1]
    rw [hv]
    simp [(hb i).2.2.1]
  have h2 : Zh₂.det = (Y₂.Z.map M.R.subtype).det * (Zh₂ (Fin.last r) (Fin.last r) - lamE Y₂ al₂ be₂) := by
    rw [det_schur _ (by rw [hsub₂]; exact hu₂), hsub₂, lamE_apply]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    have hv : (fun j : Fin r => Zh₂ j.castSucc (Fin.last r)) = fun j => ((be₂ j : M.R) : E) := by
      funext j
      rw [(hb j).2.1]
    rw [hv, (hb i).2.2.2]
  have hh : headDet M Z₁.Z = (Y₁.Z.map M.R.subtype).det := by
    unfold headDet
    rw [hsub₁]
  rw [hh, h1, h2, hsub₂] at hdet
  have hkey : Zh₂ (Fin.last r) (Fin.last r) - lamE Y₂ al₂ be₂ =
      (Z₁.Z (Fin.last r) (Fin.last r) : E) - lamE Y₁ al₁ be₁ := by
    have hu := hu₁.mul hu₂
    apply hu.mul_left_cancel
    linear_combination hdet
  have hq := hφl (Submodule.Quotient.mk be₁)
  rw [hφb, linQ_mk, linQ_mk] at hq
  have hmem : lamE Y₂ al₂ be₂ - lamE Y₁ al₁ be₁ ∈ M.Rsub := (Submodule.Quotient.eq _).1 hq
  obtain ⟨x, hx⟩ := hmem
  have hc : Zh₂ (Fin.last r) (Fin.last r) =
      (Z₁.Z (Fin.last r) (Fin.last r) : E) + (lamE Y₂ al₂ be₂ - lamE Y₁ al₁ be₁) := by
    linear_combination hkey
  rw [hc, ← hx]
  exact M.R.add_mem (Z₁.Z (Fin.last r) (Fin.last r)).2 x.2
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
