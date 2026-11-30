-- Prove2me | solution 1 for Formalism.MainNotions.InverseNormDecayBounds.gN_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:00:59.557437+00:00
-- url     : https://prove2.me/submissions/8e80a5eb-35eb-48fe-a479-2be503819c51

import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
import Theorems.hex_aa.hex_2f.Thm_Formalism_MainNotions_InverseNormDecayBounds_normInvP
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_be.hex_6d.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_isUnit_of_uh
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
open Matrix
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InverseNormDecayBounds
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WeylGroupFacts Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}
namespace Formalism.MainNotions.InverseNormDecayBounds
theorem _root_.solution {x y g : Formalism.FourierDecayAlt.B.Mat k r} (hx : x ∈ UH (Hpk k r)) (hy : y ∈ UH (Hpk k r))
    (hg : g ∈ UH (Hpk k r)) {a : ℝ} (ha : 0 ≤ a) :
    Formalism.FourierDecayAlt.B.gN (y⁻¹ * x * g) ^ (-a) ≤
      (Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g) ^ a * Formalism.FourierDecayAlt.B.gN x ^ (-a) := by
  obtain ⟨hinvP, hsub⟩ := normInvP k r
  have hyy : y * y⁻¹ = 1 := Matrix.mul_nonsing_inv y (isUnit_of_uh hy)
  have hgg : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g (isUnit_of_uh hg)
  have hx_eq : x = y * (y⁻¹ * x * g) * g⁻¹ := by
    calc x = (y * y⁻¹) * x * (g * g⁻¹) := by rw [hyy, hgg, Matrix.one_mul, Matrix.mul_one]
      _ = y * (y⁻¹ * x * g) * g⁻¹ := by simp only [Matrix.mul_assoc]
  have h1y := (hinvP y hy).2
  have h1g := (hinvP g hg).2
  have h1x := (hinvP x hx).2
  have hpos : 0 < Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g := by positivity
  have hle : Formalism.FourierDecayAlt.B.gN x / (Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g) ≤ Formalism.FourierDecayAlt.B.gN (y⁻¹ * x * g) := by
    rw [div_le_iff₀ hpos]
    calc Formalism.FourierDecayAlt.B.gN x = Formalism.FourierDecayAlt.B.gN (y * (y⁻¹ * x * g) * g⁻¹) := by rw [← hx_eq]
      _ ≤ Formalism.FourierDecayAlt.B.gN (y * (y⁻¹ * x * g)) * Formalism.FourierDecayAlt.B.gN g⁻¹ := hsub _ _
      _ ≤ Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN (y⁻¹ * x * g) * Formalism.FourierDecayAlt.B.gN g⁻¹ :=
          mul_le_mul_of_nonneg_right (hsub _ _) (Real.sqrt_nonneg _)
      _ = Formalism.FourierDecayAlt.B.gN (y⁻¹ * x * g) * (Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g) := by
          rw [(hinvP g hg).1]
          ring
  have hA : 0 < Formalism.FourierDecayAlt.B.gN x := by linarith
  calc Formalism.FourierDecayAlt.B.gN (y⁻¹ * x * g) ^ (-a)
      ≤ (Formalism.FourierDecayAlt.B.gN x / (Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g)) ^ (-a) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hA hpos) hle (neg_nonpos.mpr ha)
    _ = (Formalism.FourierDecayAlt.B.gN y * Formalism.FourierDecayAlt.B.gN g) ^ a * Formalism.FourierDecayAlt.B.gN x ^ (-a) := by
        rw [Real.div_rpow hA.le hpos.le, Real.rpow_neg hpos.le, div_inv_eq_mul, mul_comm]
end Formalism.MainNotions.InverseNormDecayBounds
