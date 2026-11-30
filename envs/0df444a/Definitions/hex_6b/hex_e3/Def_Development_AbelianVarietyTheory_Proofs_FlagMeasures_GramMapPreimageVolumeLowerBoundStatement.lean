-- Prove2me | Definitions.hex_6b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapPreimageVolumeLowerBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapPreimageVolumeLowerBoundStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:19.228759+00:00
-- url     : https://prove2.me/theorems/6be34870-898f-5029-9022-e7467f24a5f9
-- title:
--   Gram Map Preimage Volume Lower Bound Statement
-- statement:
--   Definitions and structural lemmas for Gram Map Preimage Volume Lower Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramMapPreimageVolumeLowerBoundStatement.lean

import Mathlib
import Definitions.hex_5f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapPreimageVolumeLowerBound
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


