-- Prove2me | solution 1 for GlobalTheory.T.archimedeanMatrixSmoothing_moderateGrowth
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:03:00.844484+00:00
-- url     : https://prove2.me/submissions/e7e0297c-05a4-41f4-a8ab-3eb41a8f78c1

import Mathlib
import Definitions.hex_30.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMatrixSmoothingModerateGrowth
import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandCLMInfApply
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMatrixSmoothingModerateGrowthStatement
import Theorems.hex_e6.hex_fb.Thm_GlobalTheory_JSW_MirCinf_smoothMatInf_keeps_modGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (α : (Fin n → Fin n → Cinf E) → ℂ), Continuous α → HasCompactSupport α → tsupport α ⊆ {x | IsUnit (Matrix.of x)} → ∀ W : GL (Fin n) (Cinf E) → ℂ, IsModGrowthInf W → IsModGrowthInf (smoothMatInf α W) := by
  first | exact @GlobalTheory.JSW.MirCinf.smoothMatInf_keeps_modGrowth | (intros; apply GlobalTheory.JSW.MirCinf.smoothMatInf_keeps_modGrowth <;> all_goals assumption)
