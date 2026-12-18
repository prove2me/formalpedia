-- Prove2me | solution 1 for GlobalTheory.FibVan.isForm_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:16:05.455832+00:00
-- url     : https://prove2.me/submissions/acb9c7ab-8b1b-49fa-b081-a61c57388991

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_65.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifferenceStatement
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullSecond
import Theorems.hex_f4.hex_08.Thm_GlobalTheory_FibVan_evalF_eq_xi
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_T_smoothForms_calculus_holomorphicAtlas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FibVan
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
namespace GlobalTheory.FibVan
theorem _root_.solution {ι : Type} (w : ι → A.Pt → Ev n) (hw : ∀ i, A.IsForm (fld A (w i))) (Q : MvPolynomial ι ℝ) :
    A.IsForm (xi A w Q) := by
  rw [← evalF_eq_xi]
  exact ((GlobalTheory.T.smoothForms_calculus_holomorphicAtlas M n A).2.2.2.1 ι w Q hw).1
end GlobalTheory.FibVan
