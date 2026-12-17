-- Prove2me | solution 1 for GlobalTheory.T.chern_top_pow_linear_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:53.039057+00:00
-- url     : https://prove2.me/submissions/97206329-a0e1-4331-8a11-02b7e6067d3c

import Mathlib
import Definitions.hex_a5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopPowLinearSum
import Mathlib
import Definitions.hex_fe.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGradedOfDivisors
import Definitions.hex_90.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernTopPowLinearSumStatement
import Theorems.hex_ca.hex_4b.Thm_GlobalTheory_ChernWeilLine_chernTop_pow_sum_c1
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ChernWeilLine
open ReciprocityTheory.L2DbarEstimates (V)
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {ι : Type} [Fintype ι] (t : ι → ℝ) (G : V n → Mat (fun _ : ι => 1) ℂ) (v : V n), chernTop ((∑ i, C (t i) * X (i, 1)) ^ n) G v = n.factorial / Real.pi ^ n * (∑ i, (t i : ℂ) • Matrix.of fun a b => curv (fun u => G u i) v (coordVec a) (coordVec b) 0 0).det.re := by
  first | exact @GlobalTheory.ChernWeilLine.chernTop_pow_sum_c1 | exact GlobalTheory.ChernWeilLine.chernTop_pow_sum_c1 | (intros; apply GlobalTheory.ChernWeilLine.chernTop_pow_sum_c1 <;> assumption)
end _root_.GlobalTheory.T
