-- Prove2me | Definitions.hex_b8.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingFormsGlStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingFormsGlStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-09T00:22:20.275478+00:00
-- url     : https://prove2.me/theorems/b8334210-3b22-51e5-9310-cc45489c7a61
-- title:
--   Exists Test Function Reproducing Forms Gl Statement
-- statement:
--   Definitions and structural lemmas for Exists Test Function Reproducing Forms Gl Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTestFunctionReproducingFormsGlStatement.lean

import Mathlib
import Definitions.hex_b4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingFormsGl
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology GroundTheory.Automorphic.Reduction
open scoped ContDiff


