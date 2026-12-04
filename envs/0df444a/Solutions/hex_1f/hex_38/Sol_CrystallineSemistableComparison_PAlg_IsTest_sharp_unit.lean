-- Prove2me | solution 1 for CrystallineSemistableComparison.PAlg.IsTest.sharp_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:22:51.982039+00:00
-- url     : https://prove2.me/submissions/6887a308-5522-4245-b528-96c9be1707ea

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
import Theorems.hex_96.hex_d1.Thm_CrystallineSemistableComparison_PAlg_IsTest_sharp_surjective
import Theorems.hex_a2.hex_1f.Thm_CrystallineSemistableComparison_RL_unit_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
variable {A}
namespace CrystallineSemistableComparison.PAlg
namespace IsTest
theorem _root_.solution (h : A.IsTest) (u : (A.U)ˣ) : ∃ w : (A.A)ˣ, A.sharp w = u := by
  obtain ⟨a, ha⟩ := h.sharp_surjective u
  obtain ⟨w, rfl⟩ := RL.unit_lift A a (ha ▸ u.isUnit)
  exact ⟨w, ha⟩
end IsTest
end CrystallineSemistableComparison.PAlg
