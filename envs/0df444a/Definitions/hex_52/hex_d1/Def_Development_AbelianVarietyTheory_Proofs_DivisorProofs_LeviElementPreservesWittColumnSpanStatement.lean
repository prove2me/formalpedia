-- Prove2me | Definitions.hex_52.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementPreservesWittColumnSpanStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementPreservesWittColumnSpanStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T23:25:44.845389+00:00
-- url     : https://prove2.me/theorems/52d17d54-7f51-5a3a-be88-980f80652263
-- title:
--   Levi Element Preserves Witt Column Span Statement
-- statement:
--   Definitions and structural lemmas for Levi Element Preserves Witt Column Span Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviElementPreservesWittColumnSpanStatement.lean

import Mathlib
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementPreservesWittColumnSpan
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


