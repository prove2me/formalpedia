-- Prove2me | Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRepresentsClassesWeightOne
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRepresentsClassesWeightOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:46:26.803061+00:00
-- url     : https://prove2.me/theorems/2a6ce078-2205-59a9-b7f1-c061375a9aef
-- title:
--   Transport Represents Classes Weight One
-- statement:
--   Definitions and structural lemmas for Transport Represents Classes Weight One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportRepresentsClassesWeightOne.lean

import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_2d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinAdeleAlgebraMapInj
import Definitions.hex_9f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameActionMulEquivFiniteAdelicUnitaryStatement
import Definitions.hex_36.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRationalPointsStabiliserFrameStatement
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
namespace GlobalTheory.ColClass
end GlobalTheory.ColClass


