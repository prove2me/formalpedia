-- Prove2me | solution 1 for GlobalTheory.Mean4O.AgreePf.leviAt_rsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:38.732408+00:00
-- url     : https://prove2.me/submissions/c2faaf56-1820-46f4-92bb-6aadd0aaffa4

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_5d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinearStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_de.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormulaStatement
import Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
import Theorems.hex_c7.hex_a7.Thm_GlobalTheory_Mean4O_AgreePf_leviAt_add
import Theorems.hex_f1.hex_8e.Thm_GlobalTheory_Mean4O_AgreePf_leviAt_add_rsmul
import Theorems.hex_08.hex_df.Thm_GlobalTheory_ShellMass_leviAt_add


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
namespace GlobalTheory.Mean4O.AgreePf
theorem _root_.solution {Q : LocPot X} {j : Fin A.n} {y : Fin e → ℂ} (c : ℝ)
    (hQ : CdAt A Q j y) (w : Fin e → ℂ) :
    leviAt A (Q.rsmul c) j y w = c * leviAt A Q j y w := by
  have h1 := leviAt_add_rsmul c hQ hQ w
  have h2 := leviAt_add hQ (hQ.rsmul c) w
  linarith
end GlobalTheory.Mean4O.AgreePf
