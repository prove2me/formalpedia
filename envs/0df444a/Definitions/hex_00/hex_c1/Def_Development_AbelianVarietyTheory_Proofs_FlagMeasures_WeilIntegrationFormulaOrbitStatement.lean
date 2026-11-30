-- Prove2me | Definitions.hex_00.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:48:21.270427+00:00
-- url     : https://prove2.me/theorems/00c19f48-da0a-4a19-97e4-3363c3f9cce1
-- title:
--   Weil Integration Formula Orbit Statement
-- statement:
--   Definitions and structural lemmas for Weil Integration Formula Orbit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/WeilIntegrationFormulaOrbitStatement.lean

import Mathlib
import Definitions.hex_c4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilIntegrationFormulaOrbit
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


