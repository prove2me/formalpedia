-- Prove2me | Definitions.hex_9f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LevelConjHolds
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LevelConjHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:01:38.618488+00:00
-- url     : https://prove2.me/theorems/9faa70fd-3425-56f9-a407-f46636bc932b
-- title:
--   Level Conj Holds
-- statement:
--   Definitions and structural lemmas for Level Conj Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LevelConjHolds.lean

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_07.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicCorrectionLevelCharacterStatement
import Definitions.hex_2e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameAdelicColumnLatticeLinkedReferenceStatement
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_a5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevelStatement
import Definitions.hex_01.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsCharacterEqLinkedFrameCharacterStatement
import Definitions.hex_63.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryDatumLevelPrimeSplitDegreeGramFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.St.G
end GlobalTheory.St.G


