-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.shSy_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:41:11.843278+00:00
-- url     : https://prove2.me/submissions/180828c1-8089-4d13-8498-595c6f4add42

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_7d.hex_d0.Thm_GlobalTheory_CompanionTheory_ConeKillC_Ex_of_sub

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {ι : Type} [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.ConeKillC
theorem _root_.solution {A : Sy.{w} R ι} (hA : A.Desc) : (shSy A).Desc := fun n => by
  cases n with
  | zero => exact Ex_of_sub _ fun S => inferInstanceAs (Subsingleton PUnit.{w + 1})
  | succ n => exact hA n
end GlobalTheory.CompanionTheory.ConeKillC
