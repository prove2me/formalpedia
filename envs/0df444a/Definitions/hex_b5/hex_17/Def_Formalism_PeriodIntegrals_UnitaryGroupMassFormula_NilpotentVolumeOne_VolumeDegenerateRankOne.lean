-- Prove2me | Definitions.hex_b5.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NilpotentVolumeOne_VolumeDegenerateRankOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NilpotentVolumeOne_VolumeDegenerateRankOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:52:14.466828+00:00
-- url     : https://prove2.me/theorems/b517e322-3942-413f-a603-7f39efc4a19a
-- title:
--   Volume Degenerate Rank One
-- statement:
--   Definitions and structural lemmas for Volume Degenerate Rank One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NilpotentVolumeOne/VolumeDegenerateRankOne.lean

import Mathlib
import Definitions.hex_a2.hex_42.Def_Formalism_PeriodIntegrals_VolNzeroOne
import Definitions.hex_df.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NilpotentVolumeOne_LinearIndependentFrameWithNormal
import Definitions.hex_fd.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SubgroupLocallyCompactHolds
import Definitions.hex_17.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_FundamentalDomainExists
import Definitions.hex_ec.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_DiscAll
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolNzeroOne.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory Measure
open scoped TensorProduct ENNReal NNReal
end PI.VolNzeroOne.W


