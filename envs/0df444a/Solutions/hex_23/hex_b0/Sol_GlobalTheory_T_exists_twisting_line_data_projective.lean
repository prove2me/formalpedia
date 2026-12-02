-- Prove2me | solution 1 for GlobalTheory.T.exists_twisting_line_data_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:33.229962+00:00
-- url     : https://prove2.me/submissions/94e14eeb-debd-4a6c-990c-cc487a1064be

import Mathlib
import Definitions.hex_eb.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTwistingLineDataProjective
import Mathlib
import Definitions.hex_2e.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsTautologicalLineAt
import Definitions.hex_dc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsTwistingLineDataProjectiveStatement
import Theorems.hex_64.hex_d6.Thm_GlobalTheory_CompanionTheory_ConeTwistingSheafMap_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {X : Scheme.{0}} (N : ℕ) (i : X ⟶ PSpace R N), ∃ D : E.LineData X, IsTautologicalLineAt D N i := by
  first | exact @GlobalTheory.CompanionTheory.ConeTwistingSheafMap.main | exact GlobalTheory.CompanionTheory.ConeTwistingSheafMap.main | (intros; apply GlobalTheory.CompanionTheory.ConeTwistingSheafMap.main <;> assumption)
end _root_.GlobalTheory.T
