-- Prove2me | solution 1 for GlobalTheory.Mean4O.IsBdSec.exp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:40:31.947512+00:00
-- url     : https://prove2.me/submissions/35fa58dc-e1c5-440d-838d-8f9e7fb5270a

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
variable {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (Z : Set X) (r : X → ℝ) (Om : LocPot X)
namespace GlobalTheory.Mean4O
namespace IsBdSec
theorem _root_.solution {L : LocPot X} {s : X → X → ℂ} (h : IsBdSec A Z r L s) (x : X) (hx : x ∉ Z) : Real.exp 1 ≤ r x := by
  rw [h.2.2.2.2.2 x hx, P.rW]
  linarith [h.2.2.1 x]
end IsBdSec
end GlobalTheory.Mean4O
