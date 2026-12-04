-- Prove2me | Definitions.hex_31.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ESSingleCoeffCentral
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ESSingleCoeffCentral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:50:44.977488+00:00
-- url     : https://prove2.me/theorems/31612130-7570-5b5a-88cf-e8c7e7637957
-- title:
--   ESSingle Coeff Central
-- statement:
--   Definitions and structural lemmas for ESSingle Coeff Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ESSingleCoeffCentral.lean

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TupOfOneMemLabT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
namespace GlobalTheory.LabIdem
end GlobalTheory.LabIdem


