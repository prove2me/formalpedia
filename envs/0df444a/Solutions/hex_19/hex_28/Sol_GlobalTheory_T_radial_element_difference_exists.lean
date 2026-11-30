-- Prove2me | solution 1 for GlobalTheory.T.radial_element_difference_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:18:09.271554+00:00
-- url     : https://prove2.me/submissions/1cd5271e-434c-41c8-8e34-fe415c50c148

import Mathlib
import Definitions.hex_36.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExists
import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_34.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RadialElementDifferenceExistsStatement
import Theorems.hex_9b.hex_45.Thm_GlobalTheory_PrinTwo_exists_smul_elemDiff_mem_of_radial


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (W : Submodule ℂ (k → ℂ)), (∀ Φ ∈ W, ∀ y : k, (fun x => Φ (x + y)) ∈ W) → ∀ R ∈ W, GlobalTheory.PrinTwo.IsLC R → GlobalTheory.PrinTwo.IsCS R → R 0 ≠ 0 → (∀ (u : kˣ) (x : k), ValuativeRel.valuation k (u : k) = 1 → R (u * x) = R x) → ∃ (y : k) (r : kˣ) (c : ℂ), c ≠ 0 ∧ ValuativeRel.valuation k (r : k) < ValuativeRel.valuation k y ∧ c • GlobalTheory.PrinTwo.elemDiff 0 y r ∈ W := by
  first | exact @GlobalTheory.PrinTwo.exists_smul_elemDiff_mem_of_radial | exact GlobalTheory.PrinTwo.exists_smul_elemDiff_mem_of_radial | (intros; apply GlobalTheory.PrinTwo.exists_smul_elemDiff_mem_of_radial <;> assumption)
end _root_.GlobalTheory.T
