-- Prove2me | solution 1 for GlobalTheory.CxForm.RealPull.cjCoef_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:25:18.026168+00:00
-- url     : https://prove2.me/submissions/97c725ad-6fe2-4181-b17f-90d6b1682f99

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_59.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesRealForm
import Theorems.hex_df.hex_46.Thm_GlobalTheory_CxForm_RealPull_cjCoef_bas
import Theorems.hex_86.hex_6f.Thm_GlobalTheory_CxForm_bas_empty


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.CxForm Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.RealPull
variable {n m : ℕ}
namespace GlobalTheory.CxForm.RealPull
theorem _root_.solution : cjCoef n 1 = 1 := by rw [← bas_empty, cjCoef_bas]
end GlobalTheory.CxForm.RealPull
