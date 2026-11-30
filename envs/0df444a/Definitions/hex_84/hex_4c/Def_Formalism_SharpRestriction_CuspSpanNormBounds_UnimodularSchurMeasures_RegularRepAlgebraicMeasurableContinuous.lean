-- Prove2me | Definitions.hex_84.hex_4c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:00:28.977273+00:00
-- url     : https://prove2.me/theorems/844caa5e-1145-5648-8e27-ef2afad35381
-- title:
--   Regular Rep Algebraic Measurable Continuous
-- statement:
--   Definitions and structural lemmas for Regular Rep Algebraic Measurable Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/RegularRepAlgebraicMeasurableContinuous.lean

import Definitions.hex_8c.hex_36.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionCountCuspOfTrivialIdempotent
import Definitions.hex_66.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ArchimedeanRestrictionStronglyContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
end Formalism.MainNotions.LeviCoordinates
end


