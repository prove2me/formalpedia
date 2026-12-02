-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.cx_cls_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T11:18:44.754202+00:00
-- url     : https://prove2.me/submissions/6113e189-241d-4cd2-9636-9a59a57ccff4

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_4d.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_OptUCoverPre
import Definitions.hex_ae.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_RelInjOf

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution {R : Type} [CommRing R] (Kc : Cx.{1} R) {n : ℕ} (x : Kc.X n) (hx : Kc.d n x = 0) :
    Kc.cls x hx = 0 ↔ x ∈ Kc.B n := by
  unfold Cx.cls
  rw [Submodule.Quotient.mk_eq_zero]
  rfl
end CrystallineSemistableComparison.Onto
