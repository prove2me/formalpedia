-- Prove2me | Definitions.hex_c3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIntoStepZeroFormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIntoStepZeroFormsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T03:17:09.271888+00:00
-- url     : https://prove2.me/theorems/c353cc1f-ad4f-51ba-a302-92dd8743f148
-- title:
--   Column Dictionary Into Step Zero Forms Statement
-- statement:
--   Definitions and structural lemmas for Column Dictionary Into Step Zero Forms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ColumnDictionaryIntoStepZeroFormsStatement.lean

import Mathlib
import Definitions.hex_08.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnDictionaryIntoStepZeroForms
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


