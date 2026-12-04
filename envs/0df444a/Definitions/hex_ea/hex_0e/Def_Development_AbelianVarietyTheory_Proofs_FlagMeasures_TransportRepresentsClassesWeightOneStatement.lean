-- Prove2me | Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRepresentsClassesWeightOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRepresentsClassesWeightOneStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T03:14:45.663868+00:00
-- url     : https://prove2.me/theorems/ea0e5506-d01c-5583-8f5a-3c53588c6d63
-- title:
--   Transport Represents Classes Weight One Statement
-- statement:
--   Definitions and structural lemmas for Transport Represents Classes Weight One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportRepresentsClassesWeightOneStatement.lean

import Mathlib
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportRepresentsClassesWeightOne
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


