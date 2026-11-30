-- Prove2me | solution 1 for GlobalTheory.MaxCuspCheck.cover_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:37:35.805383+00:00
-- url     : https://prove2.me/submissions/836812d4-d304-4e8b-bffc-8e478bb2d158

import Mathlib
import Definitions.hex_1e.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermitianMatrixRealizesCuspCoords
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspKilledCoefficientEqZero
import Definitions.hex_a6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MaxCuspMemCuspFormsOfKilledCoefZero
import Definitions.hex_30.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArithmeticGroupCuspCentreLattice
import Definitions.hex_da.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TransvMemZGam
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsExpoScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj.FJ Formalism.L2.Pj.QAt
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.MaxCuspCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r ρ : ℕ}
namespace GlobalTheory.MaxCuspCheck
theorem _root_.solution (X : Data E r) (ξ : Fin r → E) (h : X.IsIso ξ) :
    ∃ cu : CuspFD X 1, ξ ∈ Submodule.span E (Set.range cu.e) :=
  ⟨GlobalTheory.FJCuspCheck.cuspOfIso X ξ h.2.2 h.2.1, Submodule.subset_span ⟨0, rfl⟩⟩
end GlobalTheory.MaxCuspCheck
