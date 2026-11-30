-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfLift_isKHWVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:42:11.632818+00:00
-- url     : https://prove2.me/submissions/9242478e-4d96-46ae-a4ef-91659a7f5100

import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_a8.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockE
import Theorems.hex_10.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_diagE
import Theorems.hex_95.hex_5f.Thm_ReciprocityTheory_ChartRestriction_DS_lfLift_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {N : Type*} [AddCommGroup N] [Module ℂ N]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) {E : Fin n → Fin n → Module.End ℂ N} {μ : Fin n → ℝ}
    {x : LfIdx ε → N}
    (hw : ∀ a S, E a a (x S) + ∑ T, lfMat ε a a S T • x T = ((μ a : ℝ) : ℂ) • x S)
    (hh : ∀ a b, a < b → ε a = ε b → ∀ S, E a b (x S) + ∑ T, lfMat ε a b S T • x T = 0) :
    IsKHWVec ε (diagE ε (eT E) cpT cmT) μ (lfLift ε x) := by
  refine ⟨fun a => ?_, fun a b hab hε => ?_⟩
  · rw [lfLift_diagE]
    have h1 : (fun T => E a a (x T) + ∑ S, lfMat ε a a T S • x S) = fun T => ((μ a : ℝ) : ℂ) • x T :=
      funext fun T => hw a T
    rw [h1, lfLift_smul]
  · rw [lfLift_diagE]
    have h1 : (fun T => E a b (x T) + ∑ S, lfMat ε a b T S • x S) = fun _ => 0 :=
      funext fun T => hh a b hab hε T
    rw [h1]
    simp [lfLift]
end ReciprocityTheory.ChartRestriction.DS
