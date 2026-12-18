-- Prove2me | solution 1 for GlobalTheory.T.green_correction_log_growth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:34:15.420189+00:00
-- url     : https://prove2.me/submissions/6284f57a-79dd-42ac-9b5d-c1a774fd2113

import Mathlib
import Definitions.hex_7d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionLogGrowth
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionLogGrowthStatement
import Theorems.hex_15.hex_98.Thm_GlobalTheory_OtherInterpLog_abs_psiOf_le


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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagPoly GlobalTheory.FlagAr Filter Topology
open GlobalTheory.ArDegIndep
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun D O A T H h => ∀ x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∀ c : O.Y.Comp, ∃ C : ℝ, ∀ (u : Wt O.Y) (σ : Fin ((T.M c).n + 1)) (z : (T.M c).X σ), z ∉ (T.M c).Z σ → ∀ R : ℝ, 2 ≤ R → |psiOf h x' R u c σ z| ≤ C * ‖u‖ * Real.log ((T.M c).r σ z) := by
  first | exact @GlobalTheory.OtherInterpLog.abs_psiOf_le | exact GlobalTheory.OtherInterpLog.abs_psiOf_le | (intros; apply GlobalTheory.OtherInterpLog.abs_psiOf_le <;> assumption)
end _root_.GlobalTheory.T
