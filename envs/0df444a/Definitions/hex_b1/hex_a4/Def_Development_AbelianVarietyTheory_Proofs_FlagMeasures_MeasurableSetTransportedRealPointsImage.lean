-- Prove2me | Definitions.hex_b1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetTransportedRealPointsImage
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetTransportedRealPointsImage
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:10:58.928539+00:00
-- url     : https://prove2.me/theorems/b1a4b351-260a-5dc6-9018-1dc20870a355
-- title:
--   Measurable Set Transported Real Points Image
-- statement:
--   Definitions and structural lemmas for Measurable Set Transported Real Points Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetTransportedRealPointsImage.lean

import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CovDom
variable {D : D7}
end GlobalTheory.CovDom


