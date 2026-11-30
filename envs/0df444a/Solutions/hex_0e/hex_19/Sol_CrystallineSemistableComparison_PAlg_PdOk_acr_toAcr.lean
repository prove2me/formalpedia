-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.PdOk.acr_toAcr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:10:25.194316+00:00
-- url     : https://prove2.me/submissions/6057e766-ab29-493e-a734-7726c6552ba8

import Mathlib
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_d8.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_MapWXi
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_d8.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_MapUgAlgebraMap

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
namespace PdOk
theorem _root_.solution {f : A.A →+* B.A} (h : PdOk f) (n : ℕ) (x : A.W) :
    h.acr n (A.toAcr n x) = B.toAcr n (WittVector.map f x) :=
  congrArg (B.mkAcr n) (Subtype.ext (awayW_algebraMap f x))
end PdOk
end CrystallineSemistableComparison.PAlg
