-- Prove2me | solution 1 for P2M_GlobalTheory_UnipHaar_RadMem_prI_mul___de09f7f966a2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:12:45.799368+00:00
-- url     : https://prove2.me/submissions/f52b8b58-67c0-4a70-865b-352e5f18f335

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_7c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaising
import Theorems.hex_c9.hex_f7.Thm_P2M_GlobalTheory_UnipHaar_RadMem_prX_mul___4cc2c6db6951
import Theorems.hex_0c.hex_00.Thm_P2M_GlobalTheory_UnipHaar_RadMem_prY_mul___7e237d7cdf9e
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar GlobalTheory.Mem.UnipCocompact
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar GlobalTheory.UnipHaar.RadMem
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ : ℕ}
namespace GlobalTheory.UnipHaar.RadMem
theorem _root_.solution (hA : H.IsAdapted σ B W W₁ i₀ i₁) : prI σ W.J H * H.ι = H.ι := by
  rw [prI, Matrix.sub_mul, Matrix.sub_mul, prX_mul_ι hA, prY_mul_ι hA, Matrix.one_mul, sub_zero, sub_zero]
end GlobalTheory.UnipHaar.RadMem
