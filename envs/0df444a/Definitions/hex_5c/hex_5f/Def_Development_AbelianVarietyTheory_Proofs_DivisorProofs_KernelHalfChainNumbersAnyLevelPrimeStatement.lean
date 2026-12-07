-- Prove2me | Definitions.hex_5c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelHalfChainNumbersAnyLevelPrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelHalfChainNumbersAnyLevelPrimeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:32:05.888376+00:00
-- url     : https://prove2.me/theorems/5c5fef8c-6db1-52db-bc78-a6041b306a66
-- title:
--   Kernel Half Chain Numbers Any Level Prime Statement
-- statement:
--   Definitions and structural lemmas for Kernel Half Chain Numbers Any Level Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelHalfChainNumbersAnyLevelPrimeStatement.lean

import Mathlib
import Definitions.hex_9f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelHalfChainNumbersAnyLevelPrime
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows


