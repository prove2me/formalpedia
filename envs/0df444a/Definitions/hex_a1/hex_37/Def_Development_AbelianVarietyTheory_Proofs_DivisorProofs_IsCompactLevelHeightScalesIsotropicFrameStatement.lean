-- Prove2me | Definitions.hex_a1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrameStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T05:51:30.956949+00:00
-- url     : https://prove2.me/theorems/a137a75c-0214-54c4-bdf8-3aa87caedaf2
-- title:
--   Is Compact Level Height Scales Isotropic Frame Statement
-- statement:
--   Definitions and structural lemmas for Is Compact Level Height Scales Isotropic Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactLevelHeightScalesIsotropicFrameStatement.lean

import Mathlib
import Definitions.hex_20.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrame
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


