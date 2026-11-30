-- Prove2me | solution 1 for GlobalTheory.T.translation_dilation_stable_radial_element
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:17:41.449928+00:00
-- url     : https://prove2.me/submissions/b71d5cc4-79ca-4a25-bd16-cf13e329c2f0

import Mathlib
import Definitions.hex_84.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElement
import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationDilationStableRadialElementStatement
import Theorems.hex_4e.hex_42.Thm_GlobalTheory_PrinTwo_exists_radial_mem_of_stable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (W : Submodule ℂ (k → ℂ)), (∀ Φ ∈ W, ∀ y : k, (fun x => Φ (x + y)) ∈ W) → (∀ Φ ∈ W, ∀ a : kˣ, (fun x => Φ (a * x)) ∈ W) → ∀ Φ ∈ W, Φ ≠ 0 → GlobalTheory.PrinTwo.IsLC Φ → GlobalTheory.PrinTwo.IsCS Φ → ∃ R ∈ W, GlobalTheory.PrinTwo.IsLC R ∧ GlobalTheory.PrinTwo.IsCS R ∧ R 0 ≠ 0 ∧ ∀ (u : kˣ) (x : k), ValuativeRel.valuation k (u : k) = 1 → R (u * x) = R x := by
  first | exact @GlobalTheory.PrinTwo.exists_radial_mem_of_stable | exact GlobalTheory.PrinTwo.exists_radial_mem_of_stable | (intros; apply GlobalTheory.PrinTwo.exists_radial_mem_of_stable <;> assumption)
end _root_.GlobalTheory.T
