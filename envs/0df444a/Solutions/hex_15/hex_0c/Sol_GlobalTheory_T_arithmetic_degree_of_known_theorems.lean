-- Prove2me | solution 1 for GlobalTheory.T.arithmetic_degree_of_known_theorems
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T07:13:54.947013+00:00
-- url     : https://prove2.me/submissions/69868496-0eaa-4a4c-b25c-64d96456c433

import Mathlib
import Definitions.hex_66.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeOfHyp
import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeOfPrintsStatement
import Theorems.hex_88.hex_10.Thm_GlobalTheory_Mean4O_TieArObj_tieAr_onObj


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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Hypotheses2 → HypothesesH → OnObj fun _ _ A _ _ _ => TieAr A := by
  first | exact @GlobalTheory.Mean4O.TieArObj.tieAr_onObj | exact GlobalTheory.Mean4O.TieArObj.tieAr_onObj | (intros; apply GlobalTheory.Mean4O.TieArObj.tieAr_onObj <;> assumption)
end _root_.GlobalTheory.T
