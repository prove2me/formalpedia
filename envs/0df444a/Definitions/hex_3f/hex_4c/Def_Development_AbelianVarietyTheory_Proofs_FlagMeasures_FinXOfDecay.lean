-- Prove2me | Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinXOfDecay
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinXOfDecay
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:18:22.641753+00:00
-- url     : https://prove2.me/theorems/3f4c9581-42a6-5c9f-aac1-c70cfa953de8
-- title:
--   Fin XOf Decay
-- statement:
--   Definitions and structural lemmas for Fin XOf Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FinXOfDecay.lean

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NeatTies
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c1.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_IotaKerHolds
import Definitions.hex_a3.hex_ab.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_UnipotentInLevelSubgroup
import Definitions.hex_b3.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_FinLevi
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDimensionalHHX
import Definitions.hex_b5.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnLevelStabTriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
namespace GlobalTheory.FinitenessBundle
open Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.FinitenessBundle


