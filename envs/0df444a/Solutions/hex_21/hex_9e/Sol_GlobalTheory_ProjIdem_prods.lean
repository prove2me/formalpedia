-- Prove2me | solution 1 for GlobalTheory.ProjIdem.prods
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:59:42.255846+00:00
-- url     : https://prove2.me/submissions/5253cb9b-6ec0-4202-9831-9eecc9b15c16

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_36.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneOrthogonalIdempotents
import Theorems.hex_45.hex_70.Thm_GlobalTheory_ProjIdem_vmv_mul
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_ProjIdem_skew_flip
import Theorems.hex_4e.hex_cb.Thm_GlobalTheory_ProjIdem_formXY_E
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_da.hex_15.Thm_GlobalTheory_StdPar_yx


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar
noncomputable section
open GlobalTheory GlobalTheory.ProjIdem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ProjIdem
theorem _root_.solution (σ : E →ₐ[F] E) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E) (H : Plane E n n₁) (hσ : ∀ x, σ (σ x) = x)
    (hJ : ∀ i j, σ (J j i) = -J i j) (xx : form σ J H.x H.x = 0) (yy : form σ J H.y H.y = 0)
    (xy : form σ J H.x H.y = 1) :
    prX σ J H * prX σ J H = prX σ J H ∧ prY σ J H * prY σ J H = prY σ J H ∧
      prX σ J H * prY σ J H = 0 ∧ prY σ J H * prX σ J H = 0 := by
  have yx : form σ J H.y H.x = -1 := by rw [skew_flip σ J hσ hJ, xy, map_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prX, vmv_mul, formXY_E σ J H, xy, one_smul]
  · rw [prY, neg_mul_neg, vmv_mul, formXY_E σ J H, yx, neg_one_smul]
  · rw [prX, prY, mul_neg, vmv_mul, formXY_E σ J H, yy, zero_smul, neg_zero]
  · rw [prX, prY, neg_mul, vmv_mul, formXY_E σ J H, xx, zero_smul, neg_zero]
end GlobalTheory.ProjIdem
