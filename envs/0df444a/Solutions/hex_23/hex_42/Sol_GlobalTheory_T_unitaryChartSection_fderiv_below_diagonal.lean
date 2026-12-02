-- Prove2me | solution 1 for GlobalTheory.T.unitaryChartSection_fderiv_below_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T13:31:42.707165+00:00
-- url     : https://prove2.me/submissions/61d14901-b283-4005-82db-d94bfdd082d3

import Mathlib
import Definitions.hex_2d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFderivBelowDiagonal
import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
import Definitions.hex_b3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryChartSectionFderivBelowDiagonalStatement
import Theorems.hex_71.hex_6c.Thm_GlobalTheory_SUChartSection_dY_lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {x : Frame X.Ψ r}, IsOrth X x → ∀ (z : V (nd X)) (τ : X.Ψ) (a b : Fin r), b < a → dY X z τ a b = nmat X z τ a b := by
  first | exact @GlobalTheory.SUChartSection.dY_lower | exact GlobalTheory.SUChartSection.dY_lower | (intros; apply GlobalTheory.SUChartSection.dY_lower <;> assumption)
end _root_.GlobalTheory.T
