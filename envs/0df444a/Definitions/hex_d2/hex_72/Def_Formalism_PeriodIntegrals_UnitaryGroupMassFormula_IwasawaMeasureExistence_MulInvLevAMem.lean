-- Prove2me | Definitions.hex_d2.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MulInvLevAMem
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_MulInvLevAMem
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:53:40.534158+00:00
-- url     : https://prove2.me/theorems/d27267f4-80b1-594f-bcc8-048ff5f4e57e
-- title:
--   Mul Inv Lev AMem
-- statement:
--   Definitions and structural lemmas for Mul Inv Lev AMem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/MulInvLevAMem.lean

import Definitions.hex_13.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqOneOfUniLevi
import Definitions.hex_16.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_ContinuousProjFInv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_36.hex_3e.Thm_PI_IwaMeasEx_AfT_frF_mul
import Theorems.hex_ef.hex_40.Thm_PI_IwaMeasEx_AfT_frFi_mul
import Theorems.hex_43.hex_87.Thm_PI_IwaMeasEx_AfT_frV_mul
import Theorems.hex_c7.hex_6d.Thm_PI_IwaMeasEx_AfT_frVi_mul
import Theorems.hex_13.hex_20.Thm_PI_IwaMeasEx_LP_levGL_unitary
import Theorems.hex_72.hex_52.Thm_PI_IwaMeasEx_PD_Gm_sub
import Theorems.hex_42.hex_00.Thm_PI_IwaMeasEx_PD_antiLev_wittJ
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
namespace PI.IwaMeasEx.LP
open Matrix NumberField Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.PD PI.IwaMeasEx.AfT
open scoped TensorProduct
variable {I : AutInst} {J : ℕ} (Fr : WittFrame I J) (c : Composition J)
theorem colF_cols : Fr.colF = cols (eW Fr) (frF Fr) := by
  funext r i; rfl
theorem colV_cols (v : InfinitePlace I.F) : Fr.colV v = cols (eW Fr) (Fr.frV v) := by
  funext r i; rfl
theorem cT_star {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) : Formalism.UG.cT (starRingEnd ℂ) M = Mᴴ := by
  ext i j; rfl
theorem gramF : (Formalism.UG.cT (Formalism.UG.sigR I.cm.sig (Af I.F)) (frF Fr) * I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F)) *
    frF Fr).submatrix (eW Fr) (eW Fr) = (wittJ (J := J) Fr.J0).map (Formalism.UG.inclE (F := I.F) (Af I.F)) := by
  rw [frF, cT_map, ← Matrix.map_mul, ← Matrix.map_mul, submatrix_map]
  congr 1
  exact Gm_sub Fr
theorem gramV (v : InfinitePlace I.F) : (Formalism.UG.cT (starRingEnd ℂ) (Fr.frV v) * Formalism.REAL.Jm (I.ε v) *
    Fr.frV v).submatrix (eW Fr) (eW Fr) = (wittJ (J := J) Fr.J0).map (I.φ v) := by
  have hc : ∀ M : Matrix (Fin I.n) (Fin I.n) I.E, (M.map (I.φ v))ᴴ = Mᴴ.map (I.φ v) := fun M =>
    (conjTranspose_map _ (semiconj_phi v)).symm
  have e1 : ((I.P v)⁻¹)ᴴ * (I.P v)ᴴ = 1 := by
    rw [← conjTranspose_mul, rrg_P_mul_inv, conjTranspose_one]
  have hJm : Formalism.REAL.Jm (I.ε v) = (I.P v)ᴴ * I.J.map (I.φ v) * I.P v := (I.P_spec v).symm
  have key : (Fr.frV v)ᴴ * Formalism.REAL.Jm (I.ε v) * Fr.frV v = (Gm Fr).map (I.φ v) := by
    calc (Fr.frV v)ᴴ * Formalism.REAL.Jm (I.ε v) * Fr.frV v
        = ((Bm Fr).map (I.φ v))ᴴ * (((I.P v)⁻¹)ᴴ * (I.P v)ᴴ) * I.J.map (I.φ v) * (I.P v * (I.P v)⁻¹) *
            (Bm Fr).map (I.φ v) := by
          rw [hJm]; simp only [WittFrame.frV, conjTranspose_mul, Matrix.mul_assoc]
      _ = (Gm Fr).map (I.φ v) := by
          rw [e1, rrg_P_mul_inv, hc]; simp only [Gm, Matrix.map_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [cT_star, key, submatrix_map]
  congr 1
  exact Gm_sub Fr
theorem alevF : ALev (levW (n₀ := nz I J) c) c.length ((wittJ (J := J) Fr.J0).map (Formalism.UG.inclE (F := I.F) (Af I.F))) :=
  fun q r h => antiLev_wittJ c Fr.J0 q r (fun h' => h (by rw [Matrix.map_apply, h', map_zero]))
theorem alevV (v : InfinitePlace I.F) : ALev (levW (n₀ := nz I J) c) c.length ((wittJ (J := J) Fr.J0).map (I.φ v)) :=
  fun q r h => antiLev_wittJ c Fr.J0 q r (fun h' => h (by rw [Matrix.map_apply, h', map_zero]))
variable {Fr c}
theorem parF {x : I.GA} (hx : x ∈ parA Fr c) : projF I x ∈ parGL (cols (eW Fr) (frF Fr)) (levW c) := by
  rw [← colF_cols]; exact (Subgroup.mem_inf.1 hx).1
theorem parV {x : I.GA} (hx : x ∈ parA Fr c) (v : InfinitePlace I.F) :
    projV I v x ∈ parGL (cols (eW Fr) (Fr.frV v)) (levW c) := by
  rw [← colV_cols]; exact Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hx).2 v
def levF {x : I.GA} (hx : x ∈ parA Fr c) : I.Gf :=
  ⟨levGL (eW Fr) (levW c) (frF_mul Fr) (frFi_mul Fr) (projF I x) (parF hx),
    levGL_unitary (eW Fr) (levW c) (frF_mul Fr) (frFi_mul Fr) (parF hx) _ _ (gramF Fr) (alevF Fr c) x.2.2⟩
def levV {x : I.GA} (hx : x ∈ parA Fr c) (v : InfinitePlace I.F) : Formalism.REAL.UJ (I.ε v) :=
  ⟨levGL (eW Fr) (levW c) (frV_mul Fr v) (frVi_mul Fr v) (projV I v x) (parV hx v), by
    have hU : projV I v x ∈ Formalism.UG.UJ (starRingEnd ℂ) (Formalism.REAL.Jm (I.ε v)) := by
      show Formalism.UG.cT (starRingEnd ℂ) (uMat (x.1 v)) * Formalism.REAL.Jm (I.ε v) * uMat (x.1 v) = Formalism.REAL.Jm (I.ε v)
      rw [cT_star]; exact (x.1 v).2
    have h := levGL_unitary (eW Fr) (levW c) (frV_mul Fr v) (frVi_mul Fr v) (parV hx v) _ _ (gramV Fr v)
      (alevV Fr c v) hU
    have h' : Formalism.UG.cT (starRingEnd ℂ) ((levGL (eW Fr) (levW c) (frV_mul Fr v) (frVi_mul Fr v) (projV I v x)
        (parV hx v) : GL (Fin I.n) ℂ) : Matrix (Fin I.n) (Fin I.n) ℂ) * Formalism.REAL.Jm (I.ε v) *
        ((levGL (eW Fr) (levW c) (frV_mul Fr v) (frVi_mul Fr v) (projV I v x) (parV hx v) : GL (Fin I.n) ℂ) :
          Matrix (Fin I.n) (Fin I.n) ℂ) = Formalism.REAL.Jm (I.ε v) := h
    rw [cT_star] at h'
    exact h'⟩
def levA {x : I.GA} (hx : x ∈ parA Fr c) : I.GA := (fun v => levV hx v, levF hx)
variable (Fr c)
variable {Fr c}
end PI.IwaMeasEx.LP
end


