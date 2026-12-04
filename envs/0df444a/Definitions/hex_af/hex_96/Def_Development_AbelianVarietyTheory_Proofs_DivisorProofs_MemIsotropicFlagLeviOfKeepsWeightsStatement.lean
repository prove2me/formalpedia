-- Prove2me | Definitions.hex_af.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIsotropicFlagLeviOfKeepsWeightsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIsotropicFlagLeviOfKeepsWeightsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T21:07:30.15909+00:00
-- url     : https://prove2.me/theorems/af96af8a-662a-50cd-a396-540a1d96d54e
-- title:
--   Mem Isotropic Flag Levi Of Keeps Weights Statement
-- statement:
--   Definitions and structural lemmas for Mem Isotropic Flag Levi Of Keeps Weights Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemIsotropicFlagLeviOfKeepsWeightsStatement.lean

import Mathlib
import Definitions.hex_4a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIsotropicFlagLeviOfKeepsWeights
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory.Mem.UnipCocompact


