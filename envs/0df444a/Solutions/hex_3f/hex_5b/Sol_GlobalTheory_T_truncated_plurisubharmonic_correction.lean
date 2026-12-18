-- Prove2me | solution 1 for GlobalTheory.T.truncated_plurisubharmonic_correction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:13:27.392769+00:00
-- url     : https://prove2.me/submissions/33e4f7df-ab4e-4b49-970c-557054e5a53e

import Mathlib
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ce.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrectionStatement
import Theorems.hex_de.hex_d2.Thm_GlobalTheory_CurvInterp_curv_interp_lower
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ O _ T _ _ => ∀ c σ, ∃ (b : ReciprocityTheory.AnForm.M.LocPot ((T.M c).X σ)) (p : (T.M c).X σ → ℝ), IsPoin ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) b p ∧ ∃ C : ℝ, ∀ C' : ℝ, C ≤ C' → ∀ u (R : ℝ), 2 ≤ R → DomL O.Y.j u → PshOff ((T.M c).A σ) ((T.M c).Z σ) ((T.F c).th u σ + ReciprocityTheory.AnForm.M.LocPot.ofFun ((T.F c).phR R u σ) + (b + ReciprocityTheory.AnForm.M.LocPot.ofFun p).rsmul (C' * ‖u‖)) := by
  first | exact @GlobalTheory.CurvInterp.curv_interp_lower | exact GlobalTheory.CurvInterp.curv_interp_lower | (intros; apply GlobalTheory.CurvInterp.curv_interp_lower <;> assumption)
end _root_.GlobalTheory.T
