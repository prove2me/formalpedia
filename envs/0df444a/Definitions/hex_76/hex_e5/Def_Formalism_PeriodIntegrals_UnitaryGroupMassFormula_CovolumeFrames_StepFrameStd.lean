-- Prove2me | Definitions.hex_76.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepFrameStd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepFrameStd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:05:46.883252+00:00
-- url     : https://prove2.me/theorems/76e528d3-246d-44d1-9dec-12644f0d1eae
-- title:
--   Step Frame Std
-- statement:
--   Definitions and structural lemmas for Step Frame Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CovolumeFrames/StepFrameStd.lean

import Mathlib
import Definitions.hex_30.hex_a3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataInst
import Definitions.hex_df.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NilpotentVolumeOne_LinearIndependentFrameWithNormal
import Definitions.hex_51.hex_d7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CovolumeFrames_StepGramH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataVolumesW
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
def StepFrameStd : Prop := ∀ {D : D7} (X : HidaSetting D) (u : D.what₂.Word),
  ∃ T : X.B.I.F, (frameOf X u).IsStd X.B.I.cm.sig X.B.I.J T
end MassDataVolumesW


