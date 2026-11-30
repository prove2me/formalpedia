-- Prove2me | Definitions.hex_67.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetReductionAdelicDetNormBandStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetReductionAdelicDetNormBandStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T09:17:32.306792+00:00
-- url     : https://prove2.me/theorems/6741c09b-29ea-5e7b-b80c-fdbdaa07112c
-- title:
--   Exists Siegel Set Reduction Adelic Det Norm Band Statement
-- statement:
--   Definitions and structural lemmas for Exists Siegel Set Reduction Adelic Det Norm Band Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSiegelSetReductionAdelicDetNormBandStatement.lean

import Mathlib
import Definitions.hex_84.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelSetReductionAdelicDetNormBand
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


