-- Prove2me | Definitions.hex_8f.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_UnipotentIntegralInLevel
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_UnipotentIntegralInLevel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:45:29.781487+00:00
-- url     : https://prove2.me/theorems/8fbf085b-e779-51a4-bd84-c070149b6d44
-- title:
--   Unipotent Integral In Level
-- statement:
--   Definitions and structural lemmas for Unipotent Integral In Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/UnipotentIntegralInLevel.lean

import Mathlib
import Definitions.hex_c5.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviFixesAnisotropic
import Definitions.hex_dd.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviInt
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_93.hex_33.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_K2uGrpHolds
import Definitions.hex_ca.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocIdxLift
import Definitions.hex_59.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_NLevelHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
open Matrix
section Lift
variable (I : Formalism.MainNotions.S.AutInst)
def liftS (p : HeightOneSpectrum (𝓞 I.F)) (c : Fv I.F p ⊗[I.F] I.E) : I.E ⊗[I.F] Af I.F :=
  (Algebra.TensorProduct.comm I.F I.E (Af I.F)).symm (PI.MassDataKppVolLemmas.thetaP I p c)
end Lift
end MassDataLevelSSteps


