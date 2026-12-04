-- Prove2me | solution 1 for GlobalTheory.DatumLaw.SuppG.target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:24:19.173147+00:00
-- url     : https://prove2.me/submissions/2d490d28-f483-495d-b95e-3516588f7d4a

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsRowFrame
import Definitions.hex_d8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOne
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Theorems.hex_1a.hex_df.Thm_GlobalTheory_DatumLaw_dT_mul
import Theorems.hex_e3.hex_07.Thm_GlobalTheory_DatumLaw_matrixExtendByZero_mul
import Theorems.hex_53.hex_9e.Thm_GlobalTheory_DatumLaw_unitCharacterExtendByZero_ne_zero_of_isUnit
import Theorems.hex_db.hex_ce.Thm_GlobalTheory_DatumLaw_lamF_succ
import Theorems.hex_a3.hex_40.Thm_GlobalTheory_DatumLaw_Pat_lamF_mul
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_81.hex_64.Thm_GlobalTheory_DatumLaw_unitV_eq
import Theorems.hex_30.hex_a3.Thm_GlobalTheory_DatumLaw_SuppQ_mul
import Theorems.hex_3e.hex_41.Thm_GlobalTheory_DatumLaw_LevG_pat
import Theorems.hex_de.hex_59.Thm_GlobalTheory_DatumLaw_lamGvS_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_05.hex_50.Thm_GlobalTheory_LastSteps_Good_mul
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.DatumLaw
open Loc LocE
variable {E K : Type} [Field E] [NumberField E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
variable {a b n : ℕ} {A B C : ℕ → ℕ → E}
variable {k rS r t : ℕ}
variable (ψ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ)
namespace GlobalTheory.DatumLaw
namespace SuppG
theorem _root_.solution {i : ℕ} (hr : k + rS ≤ r) (h : IsMul (r + i * t + t) B A C)
    (hA : SuppG P k rS r t (r + i * t + t) (r + i * t) A) (hB : LevG P k rS r t (r + i * t + t) B)
    (hu : IsUnit (redP P (dT B (r + i * t + t)))) :
    SuppG P k rS r t (r + i * t + t) (r + i * t) C ∧
      valG ψ χ k r t i C * unitV (χ i) (dT B (r + i * t + t)) = lamGvS ψ χ k r t (i + 1) B * valG ψ χ k r t i A := by
  have hC := h.int hB.1 hA.1
  have hb : r + i * t ≤ r + i * t + t := Nat.le_add_right _ _
  have hm : ∀ p p', p < r + i * t → p' < r + i * t →
      red P C p p' = ∑ l ∈ Finset.range (r + i * t), red P B p l * red P A l p' := fun p p' hp hp' => by
    rw [h.red hB.1 hA.1 (by omega) hp', Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range t), add_zero]
    intro l hl
    rw [Finset.mem_range] at hl
    rw [show red P A (r + i * t + l) p' = 0 from (of_div (hA.2.1 _ _ (by omega) (by omega) hp')).2, mul_zero]
  refine ⟨⟨hC, fun p p' h1 h2 h3 => h.div hB.1 hA.1 h2 h3 fun l hl => ?_,
    (hB.pat hb).mul hr (Nat.le_add_right _ _) hA.2.2 hm⟩, ?_⟩
  · by_cases hl' : l < r + i * t
    · exact Or.inl (hB.2.2 i p l h1 h2 hl')
    · exact Or.inr (hA.2.1 l p' (by omega) hl h3)
  have hs : redP P (dT B (r + i * t + t)) = dT (red P B) (r + i * t) * dB (red P B) (r + i * t) t := by
    rw [reduction_leadingMinor hB.1 le_rfl le_rfl]
    exact dT_split fun u l hu hl => (of_div (hB.2.2 i _ _ (by omega) (by omega) hl)).2
  rw [hs] at hu
  have hne := unitCharacterExtendByZero_ne_zero_of_isUnit (χ i) (isUnit_of_mul_isUnit_left hu)
  have hb' : r + (i + 1) * t ≤ r + i * t + t := by rw [add_mul, one_mul, add_assoc]
  unfold valG
  simp only [unitV_eq]
  rw [lamGvS_eq ψ χ (by omega) hC hb le_rfl, lamGvS_eq ψ χ (by omega) hA.1 hb le_rfl,
    lamGvS_eq ψ χ (by omega) hB.1 hb' hb', (hB.pat hb).lamF_mul ψ χ (by omega) le_rfl hA.2.2 hm, lamF_succ,
    reduction_leadingMinor hC hb le_rfl, dT_mul le_rfl (fun _ _ _ _ _ => by omega) hm, matrixExtendByZero_mul, hs, matrixExtendByZero_mul,
    reduction_leadingMinor hA.1 hb le_rfl, mul_inv]
  field_simp
end SuppG
end GlobalTheory.DatumLaw
