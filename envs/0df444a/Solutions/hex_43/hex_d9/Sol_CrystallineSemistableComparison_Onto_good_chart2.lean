-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.good_chart2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:35:09.008175+00:00
-- url     : https://prove2.me/submissions/94a31ae6-dfc3-4df3-8ba3-1b5a84930475

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
import Theorems.hex_e7.hex_fc.Thm_CrystallineSemistableComparison_Onto_f_chart2
import Theorems.hex_f4.hex_67.Thm_CrystallineSemistableComparison_Auxff_closed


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
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
  {D : E.LineData Y} {d : ℕ}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution (hCL : ChartLaws) (B : Blow q i π D d) (α : B.ι) (k : Fin d) :
    DGood2 B ((B.c α).C k) (B.σ α k) := by
  haveI := B.closed
  refine ⟨B.σ_f α k, (B.c α).C_aff k, fun V h hV => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := (hCL K W Z Y q i π d (B.V α) (B.c α)).2.2.2 k V h hV
  refine ⟨⟨_, h1⟩, ⟨_, h2⟩, ?_, ?_⟩
  · rw [f_chart2 B α k V h]; exact h3
  · intro a ω
    rw [f_chart2 B α k V h]
    exact h4 a ω
end CrystallineSemistableComparison.Onto
