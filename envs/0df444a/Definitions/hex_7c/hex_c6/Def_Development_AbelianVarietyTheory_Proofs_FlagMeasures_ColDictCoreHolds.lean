-- Prove2me | Definitions.hex_7c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColDictCoreHolds
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColDictCoreHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T06:43:04.213699+00:00
-- url     : https://prove2.me/theorems/7cc64bc3-7bb0-5dcd-8519-eef43b9f5097
-- title:
--   Col Dict Core Holds
-- statement:
--   Definitions and structural lemmas for Col Dict Core Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColDictCoreHolds.lean

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_19.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralFiniteAdeleIsoCommutesWithConjugation
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRepresentsClassesWeightOneStatement
import Definitions.hex_c3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIntoStepZeroFormsStatement
import Definitions.hex_6a.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryBijectiveOfLevelMatchStatement
import Definitions.hex_03.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIsometricOfRepresentativesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St
end GlobalTheory.St


