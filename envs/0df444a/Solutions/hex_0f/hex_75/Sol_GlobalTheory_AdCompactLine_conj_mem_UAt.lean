-- Prove2me | solution 1 for GlobalTheory.AdCompactLine.conj_mem_UAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:12:13.43833+00:00
-- url     : https://prove2.me/submissions/f9586197-22ab-4884-8036-273ccdb8eaf1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelReal
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_1a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilCompactLineAction
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.RealLift
open GlobalTheory GlobalTheory.AdCompactLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.AdCompactLine
theorem _root_.solution {d : ℕ} {W : Spc F E d} (k g : UA σ W.J) (hg : g ∈ UAt σ W (evI F)) :
    k * g * k⁻¹ ∈ UAt σ W (evI F) := by
  intro u hu
  have h0 : u • (mat g - 1) = 0 := hg u hu
  have h1 : mat k * mat k⁻¹ = 1 := by
    show ((k * k⁻¹ : UA σ W.J) : GL (Fin d) (AE F E)).1 = 1
    rw [mul_inv_cancel]
    rfl
  have h2 : mat (k * g * k⁻¹) - 1 = mat k * (mat g - 1) * mat k⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
    rfl
  show u • (mat (k * g * k⁻¹) - 1) = 0
  rw [h2, ← Matrix.smul_mul, ← Matrix.mul_smul, h0, Matrix.mul_zero, Matrix.zero_mul]
end GlobalTheory.AdCompactLine
