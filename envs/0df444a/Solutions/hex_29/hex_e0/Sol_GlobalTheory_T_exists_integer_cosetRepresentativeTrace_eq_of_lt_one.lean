-- Prove2me | solution 1 for GlobalTheory.T.exists_integer_cosetRepresentativeTrace_eq_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:15.669939+00:00
-- url     : https://prove2.me/submissions/f2506142-f2db-4a89-8756-cc2abf8b29a9

import Mathlib
import Definitions.hex_1c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerCosetRepresentativeTraceEqOfLtOne
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_2b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerCosetRepresentativeTraceEqOfLtOneStatement
import Theorems.hex_e2.hex_33.Thm_P2M_GlobalTheory_AlmostEt_exists_integer_coset_trace_eq__071dc44b20dc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L], (∀ (g : G) (x : L), v (g • x) = v x) → ∀ (U : Subgroup G) [Fintype (G ⧸ U)], AlmostSep v U → ∀ e : L, (∀ g : G, g • e = e) → v e < 1 → ∃ y ∈ Fix L U, v y ≤ 1 ∧ cosetTrace U y = e := by
  first | exact @GlobalTheory.AlmostEt.exists_integer_coset_trace_eq' | exact GlobalTheory.AlmostEt.exists_integer_coset_trace_eq' | (intros; apply GlobalTheory.AlmostEt.exists_integer_coset_trace_eq' <;> assumption)
end _root_.GlobalTheory.T
