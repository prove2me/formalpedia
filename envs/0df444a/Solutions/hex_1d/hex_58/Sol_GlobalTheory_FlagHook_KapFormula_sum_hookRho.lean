-- Prove2me | solution 1 for GlobalTheory.FlagHook.KapFormula.sum_hookRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:06.926349+00:00
-- url     : https://prove2.me/submissions/9083312c-ff8d-4592-ab37-c2045104fdb3

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur
import Theorems.hex_7b.hex_bf.Thm_GlobalTheory_FlagHook_KapFormula_sum_rho
import Theorems.hex_94.hex_cc.Thm_GlobalTheory_FlagHook_KapFormula_sum_hook_indicator
import Theorems.hex_7c.hex_7f.Thm_GlobalTheory_FlagHook_Degree_sum_rho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula
namespace GlobalTheory.FlagHook.KapFormula
theorem _root_.solution (N k r : ℕ) (hr : r < k) (hk : k ≤ N) :
    ∑ c, hookRho N k r c = N * (N - 1) / 2 + k := by
  have h1 := sum_rho N
  unfold rho at h1
  unfold hookRho
  rw [Finset.sum_add_distrib, h1,
    Fin.sum_univ_eq_sum_range (fun c => if c = 0 then k - r else if c ≤ r then 1 else 0) N]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [sum_hook_indicator]
  omega
end GlobalTheory.FlagHook.KapFormula
