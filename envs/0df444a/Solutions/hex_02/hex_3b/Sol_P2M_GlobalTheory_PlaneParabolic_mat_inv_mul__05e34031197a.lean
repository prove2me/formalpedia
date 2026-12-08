-- Prove2me | solution 1 for P2M_GlobalTheory_PlaneParabolic_mat_inv_mul__05e34031197a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:27:57.307056+00:00
-- url     : https://prove2.me/submissions/376549a3-63aa-43e6-8f33-03f789f23f57

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_94.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLeviDecompositionExistsStatement
import Definitions.hex_fd.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLeviDecompositionStatement
import Definitions.hex_3d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryStabilizerIsotropicDecomposition
import Theorems.hex_de.hex_3f.Thm_P2M_GlobalTheory_PlaneParabolic_mat_mul__c51828166aef
import Theorems.hex_10.hex_75.Thm_P2M_GlobalTheory_PlaneParabolic_mat_one__ce8b85932fde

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.PlaneParabolic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.PlaneParabolic
theorem _root_.solution {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) : mat g⁻¹ * mat g = 1 := by
  rw [← mat_mul', inv_mul_cancel, mat_one']
end GlobalTheory.PlaneParabolic
