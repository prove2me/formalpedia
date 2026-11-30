-- Prove2me | Definitions.hex_74.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularColumnOpsPreserveHaarTuplesHermitiaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularColumnOpsPreserveHaarTuplesHermitiaStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T23:37:24.795919+00:00
-- url     : https://prove2.me/theorems/74c76acd-23b0-5b05-905c-2743122533e3
-- title:
--   Unitriangular Column Ops Preserve Haar Tuples Hermitia Statement
-- statement:
--   Definitions and structural lemmas for Unitriangular Column Ops Preserve Haar Tuples Hermitia Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularColumnOpsPreserveHaarTuplesHermitiaStatement.lean

import Mathlib
import Definitions.hex_12.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularColumnOpsPreserveHaarTuplesHermitia
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal


