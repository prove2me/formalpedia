-- Prove2me | Definitions.hex_48.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleBaseChangeMemIdealStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleBaseChangeMemIdealStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:42:37.214233+00:00
-- url     : https://prove2.me/theorems/4883612d-c668-501b-a718-54a733441099
-- title:
--   Adele Base Change Mem Ideal Statement
-- statement:
--   Definitions and structural lemmas for Adele Base Change Mem Ideal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdeleBaseChangeMemIdealStatement.lean

import Mathlib
import Definitions.hex_5b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleBaseChangeMemIdeal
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


