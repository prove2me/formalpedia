-- Prove2me | solution 1 for PI.VolStabS.MassDataS.inVolumesAt_of_SWS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:11:56.034496+00:00
-- url     : https://prove2.me/submissions/6bb3ebd2-132c-4eb8-af9e-36e0d9f611f8

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_f7.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_Assembly
import Definitions.hex_4d.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_InVolumesAtOfSWW
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Theorems.hex_66.hex_4e.Thm_PI_VolStabS_MassDataS_volStabXS_of
import Theorems.hex_fa.hex_4b.Thm_MassDataLevelSSteps_frameStd_holds
import Theorems.hex_9c.hex_6b.Thm_MassDataVolumesW_inVolumesAt_of_w
import Theorems.hex_a5.hex_fd.Thm_MassDataVolumesW_stepGramH_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.MassDataS
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Volumes
  Formalism.L2.SG.Measures Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub MeasureTheory MassDataVolumesW
namespace PI.VolStabS.MassDataS
theorem _root_.solution (hSW : SWXS) :
    ∀ {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (FdN FdN' : Set X.B.I.Ginf)
      (u u' : D.what₂.Word) (X0 : Fin (2 * D.R.rS + 2) → Fin X.B.I.n → X.B.I.E)
      (L : LocIn (TypX X)) (A : AnIn), InVolumesAt X hb hK FdN FdN' u u' X0 L A :=
  inVolumesAt_of_w (volStabXS_of hSW) (stepGramH_of MassDataLevelSSteps.frameStd_holds)
end PI.VolStabS.MassDataS
