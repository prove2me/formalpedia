-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_integrable_dV_bb6ab1f009e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:06:39.377149+00:00
-- url     : https://prove2.me/submissions/b681ea37-955f-45ab-af4e-e428fb02cd4a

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
import Theorems.hex_55.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuousOn_gramFun_26152b7f37be
import Theorems.hex_c4.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_resPt_584ad6e85ad5
import Theorems.hex_49.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_gramFun_smul_d9b70ec9ce8f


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
theorem _root_.solution (d : HSMDatum D Ω κ) {n r : ℕ} {b : Fin r → MvPolynomial (Ix κ) ℚ}
    (hb : ∀ k, ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b k = map (Int.castRingHom ℚ) f)
    (i j : Fin r) :
    Integrable (fun y => starRingEnd ℂ (secFun (b i) (resPt d y)) * secFun (b j) (resPt d y) *
      (wgt d.m n (resPt d y) : ℂ)) d.dV := by
  have := d.vol.1
  have hc := ResSym.continuous_degZero_resPt d (ResSym.continuousOn_gramFun d.smooth n (b i) (b j))
    fun c z hc => ResSym.gramFun_smul (hb i) (hb j) c z hc
  exact integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)
end GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
