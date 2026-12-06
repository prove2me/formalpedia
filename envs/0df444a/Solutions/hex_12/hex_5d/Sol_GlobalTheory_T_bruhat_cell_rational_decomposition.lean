-- Prove2me | solution 1 for GlobalTheory.T.bruhat_cell_rational_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:42:00.223816+00:00
-- url     : https://prove2.me/submissions/0a449509-52f2-4a09-8a2d-55c5a2d510ac

import Mathlib
import Definitions.hex_4b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatCellRationalDecomposition
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_51.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatCellRationalDecompositionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_94.hex_a3.Thm_GlobalTheory_EisCT_exists_unipRad_stabL_big


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    ∀ w ∈ ratPts σ J, (matHom _ σ J w).1 * adMat F (col0 Y) = adMat F (col0 X) →
    ∀ γ ∈ ratPts σ J, ¬ GlobalTheory.EisCT.OrthL σ J (col0 X) γ →
    ∃ ν : (ratPts σ J).subgroupOf (unipRad σ J (col0 X)), GlobalTheory.EisCT.StabL σ J (col0 X) (w * ν.1.1 * γ⁻¹) := by
  first | exact @GlobalTheory.EisCT.exists_unipRad_stabL_big | exact GlobalTheory.EisCT.exists_unipRad_stabL_big | (intros; apply GlobalTheory.EisCT.exists_unipRad_stabL_big <;> assumption)
end _root_.GlobalTheory.T
