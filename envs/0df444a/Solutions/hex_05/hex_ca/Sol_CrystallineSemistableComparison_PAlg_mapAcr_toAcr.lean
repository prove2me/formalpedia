-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.mapAcr_toAcr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:15:25.77752+00:00
-- url     : https://prove2.me/submissions/c750522c-27b8-431a-9f14-9d156ca9af3d

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_d8.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap
import Theorems.hex_0e.hex_19.Thm_CrystallineSemistableComparison_PAlg_PdOk_acr_toAcr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime]
open CrystallineSemistableComparison.PAlg
variable (A B C : PAlg l)
variable {A B C}
namespace CrystallineSemistableComparison.PAlg
theorem _root_.solution (f : A ⟶ B) (n : ℕ) (x : A.W) : mapAcr f n (A.toAcr n x) = B.toAcr n (mapW f x) :=
  (pdOk_hom f).acr_toAcr n x
end CrystallineSemistableComparison.PAlg
