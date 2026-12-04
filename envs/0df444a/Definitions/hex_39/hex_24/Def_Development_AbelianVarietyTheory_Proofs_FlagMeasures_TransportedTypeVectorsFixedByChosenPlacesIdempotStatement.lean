-- Prove2me | Definitions.hex_39.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedTypeVectorsFixedByChosenPlacesIdempotStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedTypeVectorsFixedByChosenPlacesIdempotStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:07:54.248081+00:00
-- url     : https://prove2.me/theorems/3924e775-bd8b-5f14-8bda-d56f6a90994c
-- title:
--   Transported Type Vectors Fixed By Chosen Places Idempot Statement
-- statement:
--   Definitions and structural lemmas for Transported Type Vectors Fixed By Chosen Places Idempot Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportedTypeVectorsFixedByChosenPlacesIdempotStatement.lean

import Mathlib
import Definitions.hex_5b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedTypeVectorsFixedByChosenPlacesIdempot
import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_19.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralFiniteAdeleIsoCommutesWithConjugation
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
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


