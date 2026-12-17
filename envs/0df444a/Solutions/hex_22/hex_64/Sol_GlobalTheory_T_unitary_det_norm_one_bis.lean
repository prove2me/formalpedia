-- Prove2me | solution 1 for GlobalTheory.T.unitary_det_norm_one_bis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:47.613765+00:00
-- url     : https://prove2.me/submissions/92519205-4c3e-4c2f-bd91-9ecfd6d4236d

import Mathlib
import Definitions.hex_03.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetNormOneBis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_f5.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationSplitPlaceSkewHermitianUnitar
import Definitions.hex_c8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceSplitsCompletelyNotMemEmbedding
import Definitions.hex_63.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNormOneIdeles
import Definitions.hex_99.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDetNormOneBisStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f2.hex_73.Thm_GlobalTheory_ThK_LiftConst_det_mul_conj_det_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (n : ℕ) (V : Spc F E n) (r s : ℕ), V.IsHerm σ B r s → ∀ g : UA σ V.J, (mat g).det * cA σ (mat g).det = 1 := by
  first | exact @GlobalTheory.ThK.LiftConst.det_mul_conj_det_eq_one | exact GlobalTheory.ThK.LiftConst.det_mul_conj_det_eq_one | (intros; apply GlobalTheory.ThK.LiftConst.det_mul_conj_det_eq_one <;> assumption)
end _root_.GlobalTheory.T
