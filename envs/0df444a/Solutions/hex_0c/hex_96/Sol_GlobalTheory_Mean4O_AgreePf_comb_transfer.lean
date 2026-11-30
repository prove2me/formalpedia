-- Prove2me | solution 1 for GlobalTheory.Mean4O.AgreePf.comb_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:15:18.657543+00:00
-- url     : https://prove2.me/submissions/c1a34f6c-c197-4281-8070-35471565df5d

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_5d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinearStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_de.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormulaStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
import Theorems.hex_d4.hex_e3.Thm_GlobalTheory_Mean4O_AgreePf_listForm_mono
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_Mean4O_LogTail_listForm_mono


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
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.AgreePf
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
variable {Z : Set X} {r : X → ℝ} {Om : LocPot X}
namespace GlobalTheory.Mean4O.AgreePf
theorem _root_.solution (hb : IsBd A Z r Om) {K K' : ℝ} (hK : K ≤ K') {P Q : LocPot X} (hP : IsPotential A P)
    (hPQ : LeviEq A P Q) (h : Comb A Z r Om K Q) : Comb A Z r Om K' P := by
  obtain ⟨-, T, c, h1, h2⟩ := h
  exact ⟨hP, T, c, fun l => ⟨listForm_mono hb hK (h1 l).1, (h1 l).2.trans hK⟩,
    fun j y hy hz w => (hPQ j y hy w).trans (h2 j y hy hz w)⟩
end GlobalTheory.Mean4O.AgreePf
