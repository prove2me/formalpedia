-- Prove2me | Definitions.hex_03.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIsometricOfRepresentativesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIsometricOfRepresentativesStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T04:12:10.863801+00:00
-- url     : https://prove2.me/theorems/032d6995-f788-5c83-82c7-68e4b059c456
-- title:
--   Column Dictionary Isometric Of Representatives Statement
-- statement:
--   Definitions and structural lemmas for Column Dictionary Isometric Of Representatives Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColumnDictionaryIsometricOfRepresentativesStatement.lean

import Mathlib
import Definitions.hex_c7.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIsometricOfRepresentatives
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


