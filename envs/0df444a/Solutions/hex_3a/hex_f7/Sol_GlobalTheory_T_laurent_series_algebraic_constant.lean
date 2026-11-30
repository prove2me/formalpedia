-- Prove2me | solution 1 for GlobalTheory.T.laurent_series_algebraic_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:37:38.683615+00:00
-- url     : https://prove2.me/submissions/b3802ec6-0ec1-4dd8-a813-98b2dc57f8c1

import Mathlib
import Definitions.hex_30.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesAlgebraicConstant
import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_ae.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesAlgebraicConstantStatement
import Theorems.hex_c5.hex_f8.Thm_GlobalTheory_laurentSeries_eq_C_of_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 Polynomial
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (f : LaurentSeries k), (∃ P : k[X], P ≠ 0 ∧ eval₂ HahnSeries.C f P = 0) → ∃ c : k, f = HahnSeries.C c := by
  first | exact @GlobalTheory.laurentSeries_eq_C_of_root | exact GlobalTheory.laurentSeries_eq_C_of_root | (intros; apply GlobalTheory.laurentSeries_eq_C_of_root <;> assumption)
end _root_.GlobalTheory.T
