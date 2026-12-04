-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.geometry_equivariance_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:34.604663+00:00
-- url     : https://prove2.me/submissions/8e91cd8d-24a1-492f-b2d1-be0ae5b4f99f

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_7a.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GeometryEquivarianceEmbedding
import Theorems.hex_98.hex_17.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_prW_NUW
import Theorems.hex_1a.hex_93.Thm_P2M_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_omW__N_c772bc64641a
import Theorems.hex_94.hex_13.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_unitH_UH
import Theorems.hex_e2.hex_71.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_PpG_mulVec
import Theorems.hex_45.hex_9f.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_ioG_mulVec
import Theorems.hex_38.hex_05.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_lift_eq
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S3_det_tilde
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_df.hex_dc.Thm_Formalism_FourierDecayAlt_P_unipotent_radical_closed
import Theorems.hex_db.hex_b0.Thm_Formalism_FourierDecayAlt_P_weyl_subgroup_closed
import Theorems.hex_18.hex_13.Thm_P2M_PI_UnitaryGroupMassFormula_GsFr_omW__UW_818839f23400
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_00.hex_a5.Thm_PI_UnitaryGroupMassFormula_GsFr_Phi_mulVec
import Theorems.hex_34.hex_9b.Thm_PI_UnitaryGroupMassFormula_GsFr_det_ne_of_G
import Theorems.hex_b7.hex_b0.Thm_PI_UnitaryGroupMassFormula_GsFr_lift_orth
import Theorems.hex_70.hex_dd.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_UW
import Theorems.hex_f4.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_prW_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.AdmissibleLieWords
open PI.UnitaryGroupMassFormula.GsFr PI.UnitaryGroupMassFormula.DLm.Gram
open Matrix
noncomputable section
open S3
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution : GeomEqvIo := by
  intro k r z z' hk hz hz' h hh n hn h' hh' n' hn' g hg
  have Nc := Formalism.FourierDecayAlt.P.unipotent_radical_closed k r
  have Wz := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z
  have Wz' := Formalism.FourierDecayAlt.P.weyl_subgroup_closed k r z'
  set y := h⁻¹ * n⁻¹ * g * n' * h' with hy_def
  have hyA : y = h⁻¹ * (n⁻¹ * g * n') * h' := by simp only [hy_def, Matrix.mul_assoc]
  have hgy : g * (n' * h') = n * h * y := by
    rw [hy_def]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc h h⁻¹, Matrix.mul_nonsing_inv _ (Wz.unit h hh), Matrix.one_mul,
      ← Matrix.mul_assoc n n⁻¹, Matrix.mul_nonsing_inv _ (Nc.unit n hn), Matrix.one_mul]
  have hd : (Zhat k r z z' g).det ≠ 0 := det_ne_of_G hz hz' hg.2
  have hdy : (Zhat k r z z' y).det ≠ 0 := by rw [hyA]; exact det_tilde hz hz' hn hh hn' hh' hd
  have hom : omW' k r z z' g = h' *ᵥ omW' k r z z' y := by
    rw [hyA, omW'_UW hz hz' (Wz.inv_mem h hh) hh', omW'_N hz hz' (Nc.inv_mem n hn) hn' hg.1, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (Wz'.unit h' hh'), one_mulVec]
  have hν' : nuG' z z' g = h' *ᵥ nuG' z z' y := by
    unfold nuG'; rw [hom, unitH_UH hh'.1]
  have hP : ∀ v, PpG z z' g *ᵥ (h' *ᵥ v) = h' *ᵥ (PpG z z' y *ᵥ v) := by
    intro v
    rw [PpG_mulVec, PpG_mulVec, hν', prW_UW hz' hh', Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH hh'.1, mulVec_sub, mulVec_smul]
  have hPw : ∀ v, inWb k r (PpG z z' y *ᵥ v) := by
    intro v i hi
    have h1 := (prW_mem hz' v).1 i hi
    have h2 : omW' k r z z' y i = 0 := (prW_mem hz' _).1 i hi
    simp only [PpG_mulVec, nuG', unitH, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, mul_zero, sub_zero]
  have hPhi : ∀ w, inWb k r w → Phi k r z z' g *ᵥ (h' *ᵥ w) = h *ᵥ (Phi k r z z' y *ᵥ w) := by
    intro w hw
    rw [Phi_mulVec, Phi_mulVec, lift_eq hz hz' hn hh hn' hh' hd hdy hgy hw, mulVec_mulVec _ n' h', mulVec_mulVec,
      hgy, ← mulVec_mulVec, ← mulVec_mulVec, prW_NUW hz hn hh (lift_orth hdy w)]
  have key : ∀ v, ioG z z' g *ᵥ (h' *ᵥ v) = h *ᵥ (ioG z z' y *ᵥ v) := by
    intro v; rw [ioG_mulVec, ioG_mulVec, hP, hPhi _ (hPw v)]
  have hm : ioG z z' g * h' = h * ioG z z' y := by
    ext i j
    have := congrFun (key (Pi.single j 1)) i
    rw [mulVec_mulVec, mulVec_mulVec] at this
    simpa [Matrix.mulVec_single_one] using this
  calc ioG z z' g = ioG z z' g * h' * h'⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (Wz'.unit h' hh'), Matrix.mul_one]
    _ = h * ioG z z' y * h'⁻¹ := by rw [hm]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
