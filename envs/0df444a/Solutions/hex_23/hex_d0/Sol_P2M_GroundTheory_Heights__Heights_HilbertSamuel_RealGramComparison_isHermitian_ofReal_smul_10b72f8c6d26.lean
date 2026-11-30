-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_isHermitian_ofReal_smul_10b72f8c6d26
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:57.732186+00:00
-- url     : https://prove2.me/submissions/f708763d-db12-4428-82ba-e47e5c517113

import Mathlib
import Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_74.hex_93.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_BergmanDerivSt
import Definitions.hex_e7.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRealGramComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
theorem _root_.solution {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ} (hA : A.IsHermitian) (t : ℝ) :
    ((t : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
end GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
