-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.RI.rightInvS_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:08:41.149671+00:00
-- url     : https://prove2.me/submissions/e1a72b70-99a7-46db-8200-90d26069e08b

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_da.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HpkMulVecEs
import Definitions.hex_50.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ExistsPowMulPredGe
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ba.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HaarUniquenessConjugation
import Definitions.hex_29.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SigmaFiniteOfB
import Theorems.hex_cd.hex_34.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_RI_meas_rmul
import Theorems.hex_49.hex_e9.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_RI_haarOn_sk_of_b__449caca542b9
import Theorems.hex_bc.hex_66.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_RI_muS_right
import Theorems.hex_03.hex_a7.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_RI_psiP_mul
import Theorems.hex_3a.hex_de.Thm_Formalism_FourierDecayAlt_P_HaarUniquenessConjugation_phi_closedEmbedding
import Theorems.hex_d2.hex_5c.Thm_Formalism_FourierDecayAlt_P_unipotent_haar_exists
import Theorems.hex_40.hex_8d.Thm_Formalism_FourierDecayAlt_P_weyl_haar_exists
import Theorems.hex_83.hex_44.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_PF_pFrame_holds
import Theorems.hex_6b.hex_5e.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_frameLoc_shift
import Theorems.hex_01.hex_68.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_goodPos_shift
import Theorems.hex_f0.hex_38.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_pFrame_holds
import Theorems.hex_ca.hex_71.Thm_Formalism_REAL_uJEmb
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.RI
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.RI
theorem _root_.solution (hSC : SetCorr) (hHC : HaarCorr) : RightInvS := by
  intro n r k ε e z z' T T' hF μ hμ s hs
  have hn : n = 2 * r + k + 1 := by have := hF.dim; omega
  subst hn
  obtain ⟨d, hGP⟩ := goodPos_shift hF
  have hF'' := frameLoc_shift hF d
  obtain ⟨P, hPJ, hPdet, hPe, zH, -, hzH, -, hPz, -, hTz, -⟩ :=
    pFrame_holds r k ε e z (z' + ∑ a, d a • e a) T T' hF'' hGP
  have hT : 0 < Formalism.QuantumDeterminants.Tz k r zH := by rw [hTz]; exact hF.T_pos
  obtain ⟨μW0, hW0⟩ := Formalism.FourierDecayAlt.P.weyl_haar_exists k r zH hzH hT
  obtain ⟨μN0, hN0⟩ := Formalism.FourierDecayAlt.P.unipotent_haar_exists k r
  obtain ⟨-, hC⟩ := hHC r k ε e z zH P hPJ hPdet hPe hzH hPz hT hF.k_pos
  obtain ⟨c, -, hm⟩ := hC μW0 μN0 (haarOn_sk_of_b' hW0) (haarOn_sk_of_b' hN0) μ hμ
  have hψs : P⁻¹ * Formalism.MainNotions.S.uMat s * P ∈ Formalism.QuantumDeterminants.Sset k r zH := (hSC r k ε e z zH P hPJ hPdet hPe hzH hPz hT s).1 hs
  have hme : MeasurableEmbedding (psiP (ε := ε) P) :=
    (Formalism.FourierDecayAlt.P.HaarUniquenessConjugation.phi_closedEmbedding (ε := ε) (P := P) Formalism.REAL.uJEmb hPdet).measurableEmbedding
  have hms : Measurable (fun x : Formalism.REAL.UJ ε => x * s) := (continuous_mul_const s).measurable
  have hmap : (μ.map (fun x => x * s)).map (psiP P) = μ.map (psiP P) := by
    rw [Measure.map_map hme.measurable hms]
    have : psiP P ∘ (fun x : Formalism.REAL.UJ ε => x * s) = Formalism.FourierDecayAlt.B.rmulF (P⁻¹ * Formalism.MainNotions.S.uMat s * P) ∘ psiP P := by
      funext x; exact psiP_mul hPdet x s
    rw [this, ← Measure.map_map (meas_rmul _) hme.measurable, hm, Measure.map_smul,
      muS_right hzH hT hW0 hN0 _ hψs]
  rw [← hme.comap_map (μ.map (fun x => x * s)), hmap, hme.comap_map]
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.RI
