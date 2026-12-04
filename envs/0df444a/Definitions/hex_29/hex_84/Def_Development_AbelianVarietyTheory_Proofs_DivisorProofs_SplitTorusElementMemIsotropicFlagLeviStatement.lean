-- Prove2me | Definitions.hex_29.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMemIsotropicFlagLeviStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMemIsotropicFlagLeviStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T21:07:25.071989+00:00
-- url     : https://prove2.me/theorems/298420e1-0246-58a6-948d-cbb5ebed3f17
-- title:
--   Split Torus Element Mem Isotropic Flag Levi Statement
-- statement:
--   Definitions and structural lemmas for Split Torus Element Mem Isotropic Flag Levi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusElementMemIsotropicFlagLeviStatement.lean

import Mathlib
import Definitions.hex_dc.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMemIsotropicFlagLevi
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


