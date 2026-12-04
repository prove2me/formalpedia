-- Prove2me | solution 1 for GlobalTheory.NBand.logb_le_of_le_four_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:27:52.371394+00:00
-- url     : https://prove2.me/submissions/f0e4fee9-c6a0-4841-b126-847fa357fd2c

import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_3f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableFromDataBandCondition
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.NBand
namespace GlobalTheory.NBand
theorem _root_.solution {l : ℕ} (hl : (11 : ℝ) ≤ l) {large₂ h : ℝ} (hL : 1 ≤ large₂) (h0 : 0 ≤ h)
    (hh : h ≤ 4 * Real.exp large₂) : Real.logb l h ≤ large₂ := by
  have hl1 : (1 : ℝ) < l := by linarith
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hloge : Real.log 4 + 1 ≤ Real.log l := by
    have he := Real.exp_one_lt_d9
    have : Real.log (4 * Real.exp 1) = Real.log 4 + 1 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    rw [← this]
    exact Real.log_le_log (by positivity) (by linarith)
  have hlpos : 0 < Real.log l := Real.log_pos hl1
  rcases h0.eq_or_lt with h0' | h0'
  · rw [← h0', Real.logb_zero]; linarith
  have h1 : Real.logb l h ≤ Real.logb l (4 * Real.exp large₂) := Real.logb_le_logb_of_le hl1 h0' hh
  refine h1.trans ?_
  rw [Real.logb, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, div_le_iff₀ hlpos]
  nlinarith
end GlobalTheory.NBand
