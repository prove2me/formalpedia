-- Prove2me | solution 1 for GlobalTheory.T.exists_borelInvariant_testFunction_frameChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:32:07.72451+00:00
-- url     : https://prove2.me/submissions/f064df82-8fe5-4a3c-99e9-52e66e71deea

import Mathlib
import Definitions.hex_c0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBorelInvariantTestFunctionFrameChart
import Mathlib
import Definitions.hex_5b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarChart
import Definitions.hex_23.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBorelInvariantTestFunctionFrameChartStatement
import Theorems.hex_4a.hex_77.Thm_GlobalTheory_FlagQuotHaar_TestFn_exists_invariant_test


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume GlobalTheory.FlagQuotHaar
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r), ∃ φ : Frame X.Ψ r → ℝ≥0∞, Measurable φ ∧ (∀ x ∈ X.dom, ∀ b ∈ Bor X.Ψ r, φ (rmul x b) = φ x) ∧ ∫⁻ z, φ (cpt X (baseFr X) z) ∂muF X (baseFr X) ≠ 0 ∧ ∫⁻ z, φ (cpt X (baseFr X) z) ∂muF X (baseFr X) ≠ ⊤ := by
  first | exact @GlobalTheory.FlagQuotHaar.TestFn.exists_invariant_test | exact GlobalTheory.FlagQuotHaar.TestFn.exists_invariant_test | (intros; apply GlobalTheory.FlagQuotHaar.TestFn.exists_invariant_test <;> assumption)
end _root_.GlobalTheory.T
