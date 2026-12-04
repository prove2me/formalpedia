-- Prove2me | Definitions.hex_36.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRationalPointsStabiliserFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRationalPointsStabiliserFrameStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:22:36.955295+00:00
-- url     : https://prove2.me/theorems/366acf98-dbed-515c-8d04-4aa83726b3a9
-- title:
--   Transport Rational Points Stabiliser Frame Statement
-- statement:
--   Definitions and structural lemmas for Transport Rational Points Stabiliser Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportRationalPointsStabiliserFrameStatement.lean

import Mathlib
import Definitions.hex_2e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRationalPointsStabiliserFrame
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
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


