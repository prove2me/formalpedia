-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.Dat.desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:06:38.739347+00:00
-- url     : https://prove2.me/submissions/6b882359-5dba-4d91-bc7e-92dc75d53632

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub
import Theorems.hex_93.hex_19.Thm_GlobalTheory_CompanionTheory_ConeKillC_prod_Ex
import Theorems.hex_02.hex_f5.Thm_GlobalTheory_CompanionTheory_ConeKillC_shSy_desc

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
variable {A B : Sy.{w} R ι}
namespace GlobalTheory.CompanionTheory.ConeKillC
namespace Dat
theorem _root_.solution (D : Dat A B) (hA : A.Desc) (hB : B.Desc) : D.sy.Desc := fun n =>
  prod_Ex (P := B.term n) (Q := (shSy A).term n) (hB n) (shSy_desc hA n)
end Dat
end GlobalTheory.CompanionTheory.ConeKillC
