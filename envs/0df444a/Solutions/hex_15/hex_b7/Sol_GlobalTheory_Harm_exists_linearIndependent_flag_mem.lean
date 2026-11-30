-- Prove2me | solution 1 for GlobalTheory.Harm.exists_linearIndependent_flag_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:50:22.93247+00:00
-- url     : https://prove2.me/submissions/96cbf49d-e569-46a6-8bcd-be0c1b015b12

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly
import Theorems.hex_ee.hex_73.Thm_GlobalTheory_Harm_exists_linearIndependent_flag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K V V' W ι : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V']
  [Module K V'] [AddCommGroup W] [Module K W]
namespace GlobalTheory.Harm
theorem _root_.solution {m : ℕ} (U : Submodule K V) (hm : m ≤ finrank K U)
    (v : Fin m → V) (hv : ∀ b, v b ∈ U) :
    ∃ w : Fin m → V, LinearIndependent K w ∧ (∀ a, w a ∈ U) ∧
      ∀ b, v b ∈ Submodule.span K (w '' Set.Iic b) := by
  obtain ⟨w, hw, hvw⟩ := exists_linearIndependent_flag hm (fun b => (⟨v b, hv b⟩ : U))
  refine ⟨U.subtype ∘ w, hw.map' _ U.ker_subtype, fun a => (w a).2, fun b => ?_⟩
  rw [Set.image_comp, Submodule.span_image]
  exact ⟨_, hvw b, rfl⟩
end GlobalTheory.Harm
