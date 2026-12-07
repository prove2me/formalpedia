-- Prove2me | solution 1 for P2M_GlobalTheory_IterBochner_mat_inv_mul__ae57995cd4d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:05:36.822416+00:00
-- url     : https://prove2.me/submissions/466e21d7-447c-47de-bf71-576869f2e6c1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul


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
noncomputable section
open GlobalTheory GlobalTheory.IterBochner
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.IterBochner
theorem _root_.solution {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (a : UA σ J) : mat a⁻¹ * mat a = 1 := by
  show (((a.1)⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) * (a.1 : Matrix (Fin n) (Fin n) (AE F E)) = 1
  exact Units.inv_mul _
end GlobalTheory.IterBochner
