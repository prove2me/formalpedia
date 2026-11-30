-- Prove2me | solution 1 for GlobalTheory.Amp.StabHaar.unitary_embed_parabolic_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:42:40.987672+00:00
-- url     : https://prove2.me/submissions/1487345b-f862-46fb-aa67-da4efc99e817

import Mathlib
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_57.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerSetEqRangeNormalFormStatement
import Definitions.hex_6a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicLeviEmbeddingHomomorphismProperties
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_10.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LintegralInvEqOfBiInvariantMatGroup
import Definitions.hex_e4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHaarUnimodularNormal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_74.hex_0e.Thm_GlobalTheory_Amp_Rad_cases3
import Theorems.hex_5c.hex_20.Thm_GlobalTheory_Amp_Rad_pEl_ee
import Theorems.hex_10.hex_c7.Thm_GlobalTheory_Amp_Rad_pEl_es
import Theorems.hex_71.hex_e0.Thm_GlobalTheory_Amp_Rad_pEl_ew
import Theorems.hex_00.hex_a5.Thm_GlobalTheory_Amp_Rad_pEl_se
import Theorems.hex_b4.hex_a3.Thm_GlobalTheory_Amp_Rad_pEl_ss
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_Amp_Rad_pEl_sw
import Theorems.hex_0a.hex_b0.Thm_GlobalTheory_Amp_Rad_pEl_we
import Theorems.hex_7c.hex_7d.Thm_GlobalTheory_Amp_Rad_pEl_ws
import Theorems.hex_69.hex_1f.Thm_GlobalTheory_Amp_Rad_pEl_ww
import Theorems.hex_d5.hex_f2.Thm_GlobalTheory_Amp_Rad_sum3
import Theorems.hex_4e.hex_e1.Thm_GlobalTheory_Amp_UEmb_u_ee
import Theorems.hex_4f.hex_b3.Thm_GlobalTheory_Amp_UEmb_u_em
import Theorems.hex_4d.hex_d2.Thm_GlobalTheory_Amp_UEmb_u_es
import Theorems.hex_cb.hex_16.Thm_GlobalTheory_Amp_UEmb_u_me
import Theorems.hex_5f.hex_0c.Thm_GlobalTheory_Amp_UEmb_u_mm
import Theorems.hex_3d.hex_d5.Thm_GlobalTheory_Amp_UEmb_u_ms
import Theorems.hex_09.hex_9e.Thm_GlobalTheory_Amp_UEmb_u_se
import Theorems.hex_d4.hex_b3.Thm_GlobalTheory_Amp_UEmb_u_sm
import Theorems.hex_ea.hex_46.Thm_GlobalTheory_Amp_UEmb_u_ss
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
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.StabHaar
variable {r : ℕ}
variable {k : ℕ}
namespace GlobalTheory.Amp.StabHaar
theorem _root_.solution (v : Matrix (Fin r) (Fin r) ℂ) (B B' : Fin r → Fin (k + 1) → ℂ) (S S' : Matrix (Fin r) (Fin r) ℂ)
    (e1 : ∀ a i, B' a i = ∑ c, star (v a c) * B c i)
    (e2 : ∀ a b, ∑ c, v a c * (S c b - herm (Hb k) (B b) (B c) / 2) =
      ∑ d, (S' a d - herm (Hb k) (B' d) (B' a) / 2) * star (v⁻¹ b d))
    (e3 : ∀ i b, B b i = ∑ d, B' d i * star (v⁻¹ b d)) :
    uEmb k r v * pEl k r B S = pEl k r B' S' * uEmb k r v := by
  have em : ∀ a j, uEmb k r v (eI k r a) (wI k r j) = 0 := UEmb.u_em v
  have me : ∀ a j, uEmb k r v (wI k r j) (eI k r a) = 0 := fun a j => UEmb.u_me v a j
  have mm : ∀ i j, uEmb k r v (wI k r i) (wI k r j) = if i = j then 1 else 0 := UEmb.u_mm v
  have ms : ∀ a j, uEmb k r v (wI k r j) (esI k r a) = 0 := fun a j => UEmb.u_ms v a j
  have sm : ∀ a j, uEmb k r v (esI k r a) (wI k r j) = 0 := UEmb.u_sm v
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply, Rad.sum3, Rad.sum3]
  induction x using Rad.cases3 <;> induction y using Rad.cases3 <;>
    simp only [Rad.pEl_ee, Rad.pEl_ew, Rad.pEl_es, Rad.pEl_we, Rad.pEl_ww, Rad.pEl_ws, Rad.pEl_se, Rad.pEl_sw, Rad.pEl_ss,
      UEmb.u_ee, UEmb.u_es, UEmb.u_se, UEmb.u_ss, em, me, mm, ms, sm, mul_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, mul_ite, ite_mul, mul_one, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp [e1, Finset.sum_mul, mul_assoc]
  · exact e2 _ _
  · exact e3 _ _
end GlobalTheory.Amp.StabHaar
