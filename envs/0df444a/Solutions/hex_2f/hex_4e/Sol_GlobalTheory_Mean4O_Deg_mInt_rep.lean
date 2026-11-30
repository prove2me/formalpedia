-- Prove2me | solution 1 for GlobalTheory.Mean4O.Deg.mInt_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:11:56.963848+00:00
-- url     : https://prove2.me/submissions/11f28141-a3b7-4c73-9f39-3f3e37b940cc

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Theorems.hex_cf.hex_42.Thm_GlobalTheory_LeviOnly_mInt_eq_of_leviEq
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep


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
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Deg
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [CompactSpace X] [T2Space X]
variable {V : Type} [AddCommGroup V] [Module ℝ V]
namespace GlobalTheory.Mean4O.Deg
theorem _root_.solution (A : FinHolAtlas e X) {Q P : Fin e → LocPot X} (hQ : ∀ i, IsPotential A (Q i))
    (h : ∀ i, Rep A (Q i) (P i)) : mInt A Q (fun _ => 1) = mInt A P fun _ => 1 := by
  choose hP g hg hl using h
  rw [← massIndep A Q g hQ hg]
  exact (GlobalTheory.LeviOnly.mInt_eq_of_leviEq _ X A _ _ _ hP
    (fun i => isPotentialAdd A _ _ (hQ i) (isPotential_ofFun A _ (hg i))) hl).1.symm
end GlobalTheory.Mean4O.Deg
