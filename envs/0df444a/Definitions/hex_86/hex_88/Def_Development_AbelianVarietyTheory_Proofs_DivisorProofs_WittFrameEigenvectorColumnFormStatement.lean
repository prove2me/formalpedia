-- Prove2me | Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameEigenvectorColumnFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameEigenvectorColumnFormStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T23:04:04.639614+00:00
-- url     : https://prove2.me/theorems/8688e848-5e6b-55be-91d5-6838ec83012e
-- title:
--   Witt Frame Eigenvector Column Form Statement
-- statement:
--   Definitions and structural lemmas for Witt Frame Eigenvector Column Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameEigenvectorColumnFormStatement.lean

import Mathlib
import Definitions.hex_ad.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameEigenvectorColumnForm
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
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct


