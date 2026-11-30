-- Prove2me | Definitions.hex_b0.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_LamSZero
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_LamSZero
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T22:58:24.466001+00:00
-- url     : https://prove2.me/theorems/b07663b7-7fb3-5f1d-87f9-2428c4e50f4b
-- title:
--   Lam SZero
-- statement:
--   Definitions and structural lemmas for Lam SZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormPairAlgebra/LamSZero.lean

import Definitions.hex_d8.hex_0a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_LamSMulVec
import Definitions.hex_ee.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormPairAlgebra_BRawHeadColsRight
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_65.hex_c0.Thm_Formalism_FourierDecayAlt_P_A5x3_mk_eq_zero
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c8.hex_0f.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mem_headCols_iff
import Theorems.hex_d9.hex_1c.Thm_Formalism_L2_SG_LocalCountModules_LocCnt0LAlg_mem_relC_iff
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
open Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.LocCnt0LAlg Formalism.L2.SG.LocalCountModules.UnramifiedPairingLinear
namespace Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic
variable {E : Type} [CommRing E] (O : Subring E) (cj : E →+* E) {r : ℕ}
def kap (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) : E := (Z.map O.subtype)⁻¹ (Fin.last r) (Fin.last r)
def EtaNZD (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (T T' : E) : Prop :=
  ∀ u : E, (1 - T * T' * (kap O Z * cj (kap O Z))) * u = 0 → u = 0
def elimL : (Fin (r + 1) → O) →ₗ[O] (Ix r → O) where
  toFun y := Sum.elim y 0
  map_add' a b := by funext i; rcases i with i | i <;> simp
  map_smul' c a := by funext i; rcases i with i | i <;> simp
def elimR : (Fin (r + 1) → O) →ₗ[O] (Ix r → O) where
  toFun y := Sum.elim 0 y
  map_add' a b := by funext i; rcases i with i | i <;> simp
  map_smul' c a := by funext i; rcases i with i | i <;> simp
variable (hO : ∀ x ∈ O, cj x ∈ O)
include hO
theorem elimL_mem (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (t t' : O) (k : Fin (r + 1) → O)
    (hk : k ∈ headCols Z) : elimL O k ∈ relC O cj (Z.map O.subtype) t t' := by
  obtain ⟨w, hw, rfl⟩ := (mem_headCols_iff Z k).1 hk
  rw [mem_relC_iff O cj hO]
  refine ⟨0, w, ?_, ?_⟩
  · funext j; simp [elimL]
  · funext j; simp [elimL, hw]
theorem elimR_mem (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (t t' : O) (k : Fin (r + 1) → O)
    (hk : k ∈ headCols (cjT O cj hO Z)) : elimR O k ∈ relC O cj (Z.map O.subtype) t t' := by
  obtain ⟨w, hw, rfl⟩ := (mem_headCols_iff _ k).1 hk
  rw [mem_relC_iff O cj hO]
  refine ⟨w, 0, ?_, ?_⟩
  · funext j; simp [elimR, hw]
  · funext j; simp [elimR]
def iL (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (t t' : O) :
    MbMod Z →ₗ[O] (Ix r → O) ⧸ relC O cj (Z.map O.subtype) t t' :=
  (headCols Z).liftQ ((relC O cj (Z.map O.subtype) t t').mkQ ∘ₗ elimL O) (fun k hk => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact elimL_mem O cj hO Z t t' k hk)
def iR (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) O) (t t' : O) :
    MbMod (cjT O cj hO Z) →ₗ[O] (Ix r → O) ⧸ relC O cj (Z.map O.subtype) t t' :=
  (headCols (cjT O cj hO Z)).liftQ ((relC O cj (Z.map O.subtype) t t').mkQ ∘ₗ elimR O) (fun k hk => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact elimR_mem O cj hO Z t t' k hk)
end Formalism.L2.SG.LocalCountModules.UnramifiedPairingAlgebraic


