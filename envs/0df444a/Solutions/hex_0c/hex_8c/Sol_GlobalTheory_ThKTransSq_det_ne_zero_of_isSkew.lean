-- Prove2me | solution 1 for GlobalTheory.ThKTransSq.det_ne_zero_of_isSkew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T04:58:34.084382+00:00
-- url     : https://prove2.me/submissions/5987562c-d692-4203-92da-2f3adc0467ad

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_cf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrabilityStatement
import Definitions.hex_bc.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDualStatement
import Definitions.hex_e5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralArchimedeanInvariant
import Definitions.hex_88.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegrableOnFundamentalDomainMulRight
import Definitions.hex_53.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftMatchedVanishing
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_a1.hex_6e.Thm_GlobalTheory_DblScalDet_det_ne_zero_of_hasSig
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_GramDet_det_ne_zero_of_hasSig
import Theorems.hex_4c.hex_89.Thm_GlobalTheory_HermSelfDualLoc_det_ne_zero_of_hasSig
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_28.hex_be.Thm_GlobalTheory_InertSelfDual_det_ne_zero_of_hasSig
import Theorems.hex_27.hex_d1.Thm_GlobalTheory_KDecayProof_det_ne_zero_of_hasSig
import Theorems.hex_de.hex_2a.Thm_GlobalTheory_LagrCoord_det_ne_zero_of_hasSig
import Theorems.hex_ab.hex_59.Thm_GlobalTheory_LinBarCoords_det_ne_zero_of_hasSig
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_e1.hex_57.Thm_GlobalTheory_OppLagr_det_ne_zero_of_hasSig
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_57.hex_ad.Thm_GlobalTheory_SiegelHt_det_ne_zero_of_hasSig
import Theorems.hex_cd.hex_e8.Thm_GlobalTheory_SiegelValGood_det_ne_zero_of_hasSig
import Theorems.hex_fa.hex_ae.Thm_GlobalTheory_SigDet_det_ne_zero_of_hasSig
import Theorems.hex_f7.hex_a6.Thm_GlobalTheory_SplitIdele_det_ne_zero_of_hasSig
import Theorems.hex_81.hex_47.Thm_GlobalTheory_ThKContSmall_det_ne_zero_of_hasSig
import Theorems.hex_fc.hex_f5.Thm_GlobalTheory_ThK_SqIntHerm_det_ne_zero_of_hasSig
import Theorems.hex_bf.hex_eb.Thm_GlobalTheory_ThetaRatPair_det_ne_zero_of_hasSig
import Theorems.hex_ee.hex_f5.Thm_GlobalTheory_WeilSchrodingerHerm_det_ne_zero_of_hasSig
import Theorems.hex_3b.hex_dc.Thm_GlobalTheory_det_ne_zero_of_hasSig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThKTransSq
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThKTransSq
theorem _root_.solution (σ : E →ₐ[F] E) (B : Base F E) {n : ℕ} (X : Spc F E n) {r s : ℕ}
    (hX : X.IsSkew σ B r s) : X.J.det ≠ 0 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h := GlobalTheory.det_ne_zero_of_hasSig (hX.sig w)
  rw [Matrix.det_smul] at h
  have h' := right_ne_zero_of_mul h
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det] at h'
  exact fun h0 => h' (by rw [h0, map_zero])
end GlobalTheory.ThKTransSq
