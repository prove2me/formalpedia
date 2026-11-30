-- Prove2me | solution 1 for GlobalTheory.Proof.DirectionalDerivative.keeps_mmM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:31:42.344686+00:00
-- url     : https://prove2.me/submissions/bdc6dab3-437e-4138-8f6c-3ca218b37fa4

import Mathlib
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PolynomialIntegralityJets
import Definitions.hex_8a.hex_67.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExpTieAlg
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Theorems.hex_63.hex_63.Thm_GlobalTheory_Proof_DirectionalDerivative_exists_lamHom
import Theorems.hex_3b.hex_49.Thm_GlobalTheory_Proof_DirectionalDerivative_keeps_vecY
import Theorems.hex_7c.hex_fd.Thm_GlobalTheory_Proof_DirectionalDerivative_keeps_zero
import Theorems.hex_ee.hex_8f.Thm_GlobalTheory_Proof_DirectionalDerivative_keeps_add
import Theorems.hex_19.hex_8e.Thm_GlobalTheory_Proof_DirectionalDerivative_keeps_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_13.Thm_GlobalTheory_SplitEmbSep_norm_le_one_of_isIntegral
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
open NumberField MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DirectionalDerivative
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.IndefiniteRowSideFullHecke.PolynomialIntegralityJets
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {N N' : ℕ}
  {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
namespace GlobalTheory.Proof.DirectionalDerivative
theorem _root_.solution (M : IntermediateField ℚ ℂ) [NumberField M] (hM : ∀ τ x, embT D τ x ∈ M)
    {A : Matrix (Fin N') (Fin N) D.host.E} (hA : A ∈ homL D L L') {m : D.what₂.Tau → M} (hm : m ∈ mmM D M) :
    Keeps D lam (YYl D L L') fun k => lamC lam (m k.1 : ℂ) * vecY D lam A k := by
  obtain ⟨g, hg⟩ := exists_lamHom lam (algebraMap M ℂ)
  have hg' : ∀ x : M, lamC lam (x : ℂ) = g x := hg
  simp only [hg']
  induction hm using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a, ha, rfl⟩ := hv
    have hy : a • A ∈ YYl D L L' := Submodule.subset_span ⟨a, ha, A, hA, rfl⟩
    convert keeps_vecY D lam _ hy using 2 with k
    obtain ⟨ρ, hρ⟩ := exists_lamHom lam (embT D k.1)
    have e : ((TaylorLogMetric.liftM M (embT D k.1 a) : M) : ℂ) = embT D k.1 a := by rw [TaylorLogMetric.liftM, dif_pos (hM _ _)]
    rw [← hg', e]
    simp only [vecY, tauEmb, hρ, Matrix.smul_apply, smul_eq_mul]
    rw [map_mul]
  | zero => convert keeps_zero D lam (YYl D L L') using 2; simp
  | add v w _ _ hv hw => convert keeps_add D lam _ hv hw using 2; simp [add_mul]
  | smul c v _ hv =>
    have hc : ‖g (c : M)‖ ≤ 1 :=
      GlobalTheory.SplitEmbSep.norm_le_one_of_isIntegral (map_isIntegral_int g c.isIntegral_coe)
    convert keeps_smul D lam _ hc hv using 2 with k
    have : (c • v) k.1 = (c : M) * v k.1 := rfl
    rw [this, map_mul, Pi.smul_apply, smul_eq_mul, mul_assoc]
end GlobalTheory.Proof.DirectionalDerivative
