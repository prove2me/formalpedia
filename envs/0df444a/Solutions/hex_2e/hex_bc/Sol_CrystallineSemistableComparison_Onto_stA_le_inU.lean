-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.stA_le_inU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:17:51.86852+00:00
-- url     : https://prove2.me/submissions/b3dc89ce-551c-4d11-99d1-8c4d788d26f2

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a0.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [CommRing K] {Z : Scheme.{0}}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (q : Z ⟶ Spec (CommRingCat.of K)) (V : Z.Opens) : StA q {V} ≤ inU q V := by
  rintro T ⟨-, W, hW, hT⟩
  rw [Set.mem_singleton_iff] at hW
  subst hW
  exact hT
end CrystallineSemistableComparison.Onto
