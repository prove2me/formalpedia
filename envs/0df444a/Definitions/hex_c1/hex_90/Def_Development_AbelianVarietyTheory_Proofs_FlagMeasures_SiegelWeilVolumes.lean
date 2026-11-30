-- Prove2me | Definitions.hex_c1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelWeilVolumes
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelWeilVolumes
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:45:57.402059+00:00
-- url     : https://prove2.me/theorems/c1909294-9024-548d-995f-5bd1cec740ff
-- title:
--   Siegel Weil Volumes
-- statement:
--   Definitions and structural lemmas for Siegel Weil Volumes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelWeilVolumes.lean

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_4c.hex_6d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_SiegelWeilNarrowOfWide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
namespace GlobalTheory.St
end GlobalTheory.St


