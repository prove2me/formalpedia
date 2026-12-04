-- Prove2me | solution 1 for GlobalTheory.JSW.MirCinf.SmoothGrowth.continuous_htInf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:53:42.608621+00:00
-- url     : https://prove2.me/submissions/67fa3d69-7526-458e-989f-082940ab280f

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_df.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanModerateGrowthMatrixSmoothingIntegr
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_JSW_MirCinf_SmoothGrowth_continuous_compGL
import Theorems.hex_99.hex_1d.Thm_GlobalTheory_JSW_continuous_htGL
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
open GlobalTheory.JSW.MirCinf.SmoothGrowth
namespace GlobalTheory.JSW.MirCinf.SmoothGrowth
theorem _root_.solution : Continuous (htInf : GL (Fin n) (Cinf E) → ℝ) := by
  unfold htInf
  exact continuous_finset_prod _ fun w _ => continuous_htGL.comp (continuous_compGL w)
end GlobalTheory.JSW.MirCinf.SmoothGrowth
