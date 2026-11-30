-- Prove2me | solution 1 for GlobalTheory.IwConst.LiePos.inG_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:28:54.992627+00:00
-- url     : https://prove2.me/submissions/ab05a457-f78e-459d-aa73-b30b7c28e894

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_95.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagRadicalLowersLeviKeepsStatement
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraOfIsCutOutByRealMatrixAlgebraStatement
import Definitions.hex_74.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceLoweringMulKeepingIsotropicFlagStatement
import Definitions.hex_d5.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaLieAlgebrasRelativePosition
import Theorems.hex_bd.hex_91.Thm_GlobalTheory_IwConst_IsCut_inG


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.LiePos
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.IwConst.LiePos
theorem _root_.solution {X Y : Matrix (Fin n) (Fin n) ℂ} (h : Formalism.REAL.inG ε X) (k : Formalism.REAL.inG ε Y) :
    Formalism.REAL.inG ε (X - Y) := by
  unfold Formalism.REAL.inG at *
  rw [conjTranspose_sub, sub_mul, mul_sub]
  rw [show Xᴴ * Formalism.REAL.Jm ε - Yᴴ * Formalism.REAL.Jm ε + (Formalism.REAL.Jm ε * X - Formalism.REAL.Jm ε * Y) =
      (Xᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * X) - (Yᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * Y) by abel, h, k, sub_zero]
end GlobalTheory.IwConst.LiePos
