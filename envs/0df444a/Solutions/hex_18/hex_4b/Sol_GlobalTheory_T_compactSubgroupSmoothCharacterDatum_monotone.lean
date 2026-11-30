-- Prove2me | solution 1 for GlobalTheory.T.compactSubgroupSmoothCharacterDatum_monotone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:51.386878+00:00
-- url     : https://prove2.me/submissions/8f81bf8d-31ba-4fac-97cc-0fa42b34faa2

import Mathlib
import Definitions.hex_76.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSubgroupSmoothCharacterDatumMonotone
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_bc.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactSubgroupSmoothCharacterDatumMonotoneStatement
import Theorems.hex_f9.hex_55.Thm_GlobalTheory_StripGrp_strip_datum_monotone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ) (r : ℕ) (ϖ : k), (∀ i, IsSmoothChar (ψ i)) → ϖ ≠ 0 → valuation k ϖ < 1 → (∀ x : k, valuation k x < 1 → valuation k x ≤ valuation k ϖ) → (∀ m, Datum (strip ψ r ϖ m) (fun _ => 1)) ∧ Monotone (strip ψ r ϖ) := by
  first | exact @GlobalTheory.StripGrp.strip_datum_monotone | exact GlobalTheory.StripGrp.strip_datum_monotone | (intros; apply GlobalTheory.StripGrp.strip_datum_monotone <;> assumption)
end _root_.GlobalTheory.T
