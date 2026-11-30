-- Prove2me | solution 1 for GlobalTheory.Mean4O.RegFam.leviAt_sub_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:13:47.243836+00:00
-- url     : https://prove2.me/submissions/bb77ddaa-a056-4e61-b187-ce7afffc8fb1

import Mathlib
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLogInvSqDivLeSmall
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinear
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtSubConst
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_62.hex_15.Thm_GlobalTheory_Mean4O_Deg_leviAt_const
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_Mean4O_Deg_leviAt_rsmul
import Theorems.hex_40.hex_b0.Thm_GlobalTheory_Mean4O_Deg_smooth_const
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.RegFam
open GlobalTheory.Mean4O.Deg (leviAt_add leviAt_rsmul leviAt_const smooth_const)
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.Mean4O.RegFam
theorem _root_.solution {g : X → ℝ} (hg : A.Smooth g) (b : ℝ) (j : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ (A.chart j).target) (w : Fin e → ℂ) :
    leviAt A (LocPot.ofFun fun x => g x - b) j y w = leviAt A (LocPot.ofFun g) j y w := by
  have h := leviAt_add A (isPotential_ofFun A _ hg) (isPotential_ofFun A _ (smooth_const A (-b))) j hy w
  rw [leviAt_const, add_zero] at h
  rw [← h]
  exact congrArg (levi · y w) (funext fun _ => sub_eq_add_neg _ _)
end GlobalTheory.Mean4O.RegFam
