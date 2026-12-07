-- Prove2me | solution 1 for GlobalTheory.T.skew_hermitian_determinant_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:51:24.829657+00:00
-- url     : https://prove2.me/submissions/7615becd-be10-42ed-b72b-17b1d160e505

import Mathlib
import Definitions.hex_86.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDeterminantNeZero
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e3.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDeterminantNeZeroStatement
import Theorems.hex_ad.hex_dd.Thm_Formalism_DivisionValues_RationalHermitianForm_det_ne_zero
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_4a.hex_ef.Thm_GlobalTheory_SkewGramDet_det_ne_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d : ℕ) (W : Spc F E d) (r s : ℕ), W.IsSkew σ B r s → W.J.det ≠ 0 := by
  first | exact @GlobalTheory.SkewGramDet.det_ne_zero | exact GlobalTheory.SkewGramDet.det_ne_zero | (intros; apply GlobalTheory.SkewGramDet.det_ne_zero <;> assumption)
end _root_.GlobalTheory.T
