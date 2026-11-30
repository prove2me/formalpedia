-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.shear_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:51:42.793628+00:00
-- url     : https://prove2.me/submissions/04db5d99-298f-4076-97be-e936fd6706d4

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_bd.hex_54.Thm_Formalism_MainNotions_BridgeCSB_Fil_sub
import Theorems.hex_11.hex_12.Thm_Formalism_MainNotions_BridgeCSB_Fil_exp_sub_exp
import Theorems.hex_ce.hex_d6.Thm_Formalism_MainNotions_BridgeCSB_Fil_of_exp
import Theorems.hex_98.hex_46.Thm_Formalism_MainNotions_BridgeCSB_Fil_Lc_iff
import Theorems.hex_03.hex_4b.Thm_Formalism_MainNotions_BridgeCSB_of_Ex
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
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
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution {n0 : Mat k r} (hn0 : n0 ∈ Nset k r) (T : (Ix k r → ℝ) → (Ix k r → ℝ))
    (hT : ∀ x, Ex (T x) = lmulM n0 (Ex x)) (i : Ix k r) (x y : Ix k r → ℝ)
    (hxy : ∀ j, htI j < htI i → x j = y j) : T x i - x i = T y i - y i := by
  set p := htI i
  have hXY : Fil p (Lc x - Lc y) := by
    rw [← map_sub, Fil_Lc_iff]
    intro j hj; simp [hxy j hj]
  have eX : NormedSpace.exp (Lc (T x)) = n0 * NormedSpace.exp (Lc x) := by rw [← of_Ex, hT]; rfl
  have eY : NormedSpace.exp (Lc (T y)) = n0 * NormedSpace.exp (Lc y) := by rw [← of_Ex, hT]; rfl
  have hX := (Lc_mem x).1
  have hY := (Lc_mem y).1
  have hX' := (Lc_mem (T x)).1
  have hY' := (Lc_mem (T y)).1
  have h1 := Fil.exp_sub_exp hX hY hXY
  have h2 : Fil p (NormedSpace.exp (Lc x) - NormedSpace.exp (Lc y)) := by
    have := (h1.mono (Nat.le_succ p)).add hXY
    simpa using this
  have hn1 : Fil 1 (n0 - 1) := ((mem_N_iff n0).1 hn0).2
  have h4 : Fil (p + 1) ((n0 - 1) * (NormedSpace.exp (Lc x) - NormedSpace.exp (Lc y))) := by
    have := hn1.mul h2; rwa [add_comm] at this
  have h3 : NormedSpace.exp (Lc (T x)) - NormedSpace.exp (Lc (T y)) =
      (NormedSpace.exp (Lc x) - NormedSpace.exp (Lc y)) + (n0 - 1) * (NormedSpace.exp (Lc x) - NormedSpace.exp (Lc y)) := by
    rw [eX, eY, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub]; abel
  have h5 : Fil p (NormedSpace.exp (Lc (T x)) - NormedSpace.exp (Lc (T y))) := by
    rw [h3]; exact h2.add (h4.mono (Nat.le_succ p))
  have h6 := Fil.of_exp hX' hY' h5
  have h7 := Fil.exp_sub_exp hX' hY' h6
  have h8 : Fil (p + 1) (Lc (((T x) - x) - ((T y) - y))) := by
    have e : Lc (((T x) - x) - ((T y) - y)) =
        ((NormedSpace.exp (Lc x) - NormedSpace.exp (Lc y) - (Lc x - Lc y)) +
          (n0 - 1) * (NormedSpace.exp (Lc x) - NormedSpace.exp (Lc y))) -
        ((NormedSpace.exp (Lc (T x)) - NormedSpace.exp (Lc (T y))) - (Lc (T x) - Lc (T y))) := by
      rw [h3]; simp only [map_sub]; abel
    rw [e]
    exact (h1.add h4).sub h7
  have := (Fil_Lc_iff (p + 1) _).1 h8 i (Nat.lt_succ_self p)
  simp only [Pi.sub_apply] at this
  linarith
end Formalism.MainNotions.BridgeCSB
