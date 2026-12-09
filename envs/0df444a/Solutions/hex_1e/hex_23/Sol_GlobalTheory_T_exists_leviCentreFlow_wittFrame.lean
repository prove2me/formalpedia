-- Prove2me | solution 1 for GlobalTheory.T.exists_leviCentreFlow_wittFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T17:39:33.682508+00:00
-- url     : https://prove2.me/submissions/36d79a54-808c-4c2c-a6db-adbe071ece3e

import Mathlib
import Definitions.hex_a0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCentreFlowWittFrame
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_2e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviCentreFlowWittFrameStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_1c.hex_27.Thm_GlobalTheory_ResidueEisenstein_exists_isFlowJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∃ b : ℝ → GAd σ J, IsFlowJ σ J X Y b := by
  first | exact @GlobalTheory.ResidueEisenstein.exists_isFlowJ | exact GlobalTheory.ResidueEisenstein.exists_isFlowJ | (intros; apply GlobalTheory.ResidueEisenstein.exists_isFlowJ <;> assumption)
end _root_.GlobalTheory.T
