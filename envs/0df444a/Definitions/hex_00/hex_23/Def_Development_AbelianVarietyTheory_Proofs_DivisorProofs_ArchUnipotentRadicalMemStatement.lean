-- Prove2me | Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMemStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMemStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T22:48:58.962021+00:00
-- url     : https://prove2.me/theorems/002394f0-8505-5d4e-9413-a62b116f4a88
-- title:
--   Arch Unipotent Radical Mem Statement
-- statement:
--   Definitions and structural lemmas for Arch Unipotent Radical Mem Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchUnipotentRadicalMemStatement.lean

import Mathlib
import Definitions.hex_71.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchUnipotentRadicalMem
import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.TorFin
open GlobalTheory.Orb (archMat)
open scoped TensorProduct


