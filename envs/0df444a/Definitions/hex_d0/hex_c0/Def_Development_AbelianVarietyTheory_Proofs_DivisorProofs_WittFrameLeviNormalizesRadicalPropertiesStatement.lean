-- Prove2me | Definitions.hex_d0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLeviNormalizesRadicalPropertiesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLeviNormalizesRadicalPropertiesStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T05:50:21.724589+00:00
-- url     : https://prove2.me/theorems/d0c09751-58a2-538f-9ae5-875bc11b5b28
-- title:
--   Witt Frame Levi Normalizes Radical Properties Statement
-- statement:
--   Definitions and structural lemmas for Witt Frame Levi Normalizes Radical Properties Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLeviNormalizesRadicalPropertiesStatement.lean

import Mathlib
import Definitions.hex_60.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLeviNormalizesRadicalProperties
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)


