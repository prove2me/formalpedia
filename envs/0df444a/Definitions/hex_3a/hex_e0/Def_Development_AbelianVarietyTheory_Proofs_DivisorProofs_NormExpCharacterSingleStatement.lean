-- Prove2me | Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingleStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T23:47:52.729168+00:00
-- url     : https://prove2.me/theorems/3ae00f57-3a73-5861-a393-58ed876d91c9
-- title:
--   Norm Exp Character Single Statement
-- statement:
--   Definitions and structural lemmas for Norm Exp Character Single Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormExpCharacterSingleStatement.lean

import Mathlib
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingle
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


