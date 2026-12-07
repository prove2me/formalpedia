-- Prove2me | solution 1 for GlobalTheory.T.projectionFormulaAndChernDegree_of_heightProjection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T19:16:07.506595+00:00
-- url     : https://prove2.me/submissions/8448c1af-801a-4ba9-94a1-32a16769fc51

import Mathlib
import Definitions.hex_f4.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionFormulaAndChernDegreeOfHeightProjectio
import Definitions.hex_53.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__GenericOfIsIsoRestrict_b1b2d6bc2924fe46
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_82.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectionFormulaAndChernDegreeOfHeightProjectioStatement
import Theorems.hex_a7.hex_86.Thm_GlobalTheory_Published_arDegree_of_heightProjection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.HeightProjection → GlobalTheory.Published.ChernDegreeComplex → GlobalTheory.Published.ArDegree := by
  first | exact @GlobalTheory.Published.arDegree_of_heightProjection | exact GlobalTheory.Published.arDegree_of_heightProjection | (intros; apply GlobalTheory.Published.arDegree_of_heightProjection <;> assumption)
end _root_.GlobalTheory.T
