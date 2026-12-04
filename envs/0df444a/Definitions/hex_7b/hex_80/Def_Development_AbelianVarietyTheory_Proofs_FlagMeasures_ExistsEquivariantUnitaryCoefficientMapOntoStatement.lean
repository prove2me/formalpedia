-- Prove2me | Definitions.hex_7b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEquivariantUnitaryCoefficientMapOntoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEquivariantUnitaryCoefficientMapOntoStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:19.347681+00:00
-- url     : https://prove2.me/theorems/7b80a6cf-2a7c-5f5b-96a8-df8821a0ef48
-- title:
--   Exists Equivariant Unitary Coefficient Map Onto Statement
-- statement:
--   Definitions and structural lemmas for Exists Equivariant Unitary Coefficient Map Onto Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsEquivariantUnitaryCoefficientMapOntoStatement.lean

import Mathlib
import Definitions.hex_54.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEquivariantUnitaryCoefficientMapOnto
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


