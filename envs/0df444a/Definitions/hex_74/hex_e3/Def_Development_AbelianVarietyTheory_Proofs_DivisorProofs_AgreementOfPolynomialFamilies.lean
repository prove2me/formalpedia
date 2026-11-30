-- Prove2me | Definitions.hex_74.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AgreementOfPolynomialFamilies
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:09:03.499582+00:00
-- url     : https://prove2.me/theorems/74e3b6ce-07bc-5a15-b6d1-04dde015e75e
-- title:
--   Agreement Of Polynomial Families
-- statement:
--   Definitions and structural lemmas for Agreement Of Polynomial Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AgreementOfPolynomialFamilies.lean

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_5d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinearStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_de.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormulaStatement
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul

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
namespace GlobalTheory.Mean4O.AgreePf
section One
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
def CdAt (A : FinHolAtlas e X) (P : LocPot X) (j : Fin A.n) (y : Fin e → ℂ) : Prop :=
  ContDiffAt ℝ 2 (P.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y
theorem CdAt.rsmul {P : LocPot X} {j : Fin A.n} {y : Fin e → ℂ} (c : ℝ) (hP : CdAt A P j y) :
    CdAt A (P.rsmul c) j y := ContDiffAt.mul contDiffAt_const hP
variable {Z : Set X} {r : X → ℝ} {Om : LocPot X}
end One
end GlobalTheory.Mean4O.AgreePf


