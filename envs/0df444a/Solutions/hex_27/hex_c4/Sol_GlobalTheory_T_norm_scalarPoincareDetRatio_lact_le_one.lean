-- Prove2me | solution 1 for GlobalTheory.T.norm_scalarPoincareDetRatio_lact_le_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:29:37.172483+00:00
-- url     : https://prove2.me/submissions/46c0f100-e630-44b1-847a-330fd0c23445

import Mathlib
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormScalarPoincareDetRatioLactLeOne
import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_c3.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormScalarPoincareDetRatioLactLeOneStatement
import Theorems.hex_2a.hex_e9.Thm_GlobalTheory_ScalarPoin_norm_qS_lact_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (x0 : Frame X.Ψ r), IsOrth X x0 → ∀ γ ∈ X.Γ, ‖qS X x0 1 (lact γ x0)‖ ≤ 1 ∧ (‖qS X x0 1 (lact γ x0)‖ = 1 → ∀ τ, (KU.gm X x0 γ τ).toBlocks₁₂ = 0) := by
  first | exact @GlobalTheory.ScalarPoin.norm_qS_lact_le | exact GlobalTheory.ScalarPoin.norm_qS_lact_le | (intros; apply GlobalTheory.ScalarPoin.norm_qS_lact_le <;> assumption)
