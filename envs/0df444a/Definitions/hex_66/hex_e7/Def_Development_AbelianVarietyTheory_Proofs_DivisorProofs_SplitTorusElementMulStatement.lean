-- Prove2me | Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMulStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T23:01:05.319529+00:00
-- url     : https://prove2.me/theorems/66e7d289-9a4c-507a-90bd-a7e2e0387847
-- title:
--   Split Torus Element Mul Statement
-- statement:
--   Definitions and structural lemmas for Split Torus Element Mul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitTorusElementMulStatement.lean

import Mathlib
import Definitions.hex_c8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMul
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct


