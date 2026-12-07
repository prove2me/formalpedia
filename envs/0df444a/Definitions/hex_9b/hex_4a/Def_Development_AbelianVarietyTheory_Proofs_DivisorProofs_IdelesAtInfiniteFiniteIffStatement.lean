-- Prove2me | Definitions.hex_9b.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAtInfiniteFiniteIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAtInfiniteFiniteIffStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T13:31:13.860595+00:00
-- url     : https://prove2.me/theorems/9b4a02ec-eeb2-519e-b16a-ab0cce8117e5
-- title:
--   Ideles At Infinite Finite Iff Statement
-- statement:
--   Definitions and structural lemmas for Ideles At Infinite Finite Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdelesAtInfiniteFiniteIffStatement.lean

import Mathlib
import Definitions.hex_14.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesAtInfiniteFiniteIff
import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_8d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TmulMemLocId
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_aa.hex_e5.Def_GroundTheory_GlobalFields_TateThesis_AdeleIdealMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped nonZeroDivisors TensorProduct


