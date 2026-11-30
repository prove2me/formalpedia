-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter.LFunction_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:20.086546+00:00
-- url     : https://prove2.me/submissions/0fd00114-f0cc-4d88-9027-c40e94d09a1d

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Theorems.hex_b6.hex_98.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_chi_ne_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
theorem _root_.solution (H : Host E) :
    (chi H).LFunction 1 ≠ 0 ∧ DifferentiableAt ℂ (chi H).LFunction 1 :=
  ⟨DirichletCharacter.LFunction_apply_one_ne_zero (chi_ne_one H),
    (chi H).differentiableAt_LFunction 1 (Or.inr (chi_ne_one H))⟩
end GlobalTheory.IndefiniteRowSideFullHecke.LogarithmicDifferentialCharacter
