-- Prove2me | Definitions.hex_45.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesLowestKTypeUnitUnitaryFormalDegreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesLowestKTypeUnitUnitaryFormalDegreeStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:01:16.764054+00:00
-- url     : https://prove2.me/theorems/457b26f8-fafb-52b6-abc1-645a4a383209
-- title:
--   Discrete Series Lowest KType Unit Unitary Formal Degree Statement
-- statement:
--   Definitions and structural lemmas for Discrete Series Lowest KType Unit Unitary Formal Degree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiscreteSeriesLowestKTypeUnitUnitaryFormalDegreeStatement.lean

import Mathlib
import Definitions.hex_1d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesLowestKTypeUnitUnitaryFormalDegree
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Classical


