-- Prove2me | solution 1 for GlobalTheory.T.arithIntersection_forms_of_archimedean_statements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T16:57:33.738272+00:00
-- url     : https://prove2.me/submissions/280b4183-3d30-4a88-9a69-9ef792e8f5f9

import Mathlib
import Definitions.hex_ea.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormsOfArchimedeanStatements
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormsOfArchimedeanStatementsStatement
import Theorems.hex_cb.hex_05.Thm_GlobalTheory_MixHtCalc_arFormExists_arMix_heightProjection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ArchInteg → ArchRecip → GlobalTheory.Published.ArFormExists ∧ GlobalTheory.Published.ArMix ∧ GlobalTheory.Published.HeightProjection := by
  first | exact @GlobalTheory.MixHtCalc.arFormExists_arMix_heightProjection | exact GlobalTheory.MixHtCalc.arFormExists_arMix_heightProjection | (intros; apply GlobalTheory.MixHtCalc.arFormExists_arMix_heightProjection <;> assumption)
end _root_.GlobalTheory.T
