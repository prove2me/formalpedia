-- Prove2me | Definitions.hex_02.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPartitionRowsNumericDatumMemIccStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPartitionRowsNumericDatumMemIccStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:44:39.031491+00:00
-- url     : https://prove2.me/theorems/02403a75-a8f9-582b-bdb4-77b0649d1d8a
-- title:
--   Fock Partition Rows Numeric Datum Mem Icc Statement
-- statement:
--   Definitions and structural lemmas for Fock Partition Rows Numeric Datum Mem Icc Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FockPartitionRowsNumericDatumMemIccStatement.lean

import Mathlib
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPartitionRowsNumericDatumMemIcc
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Core GlobalTheory.Core.Ht2 GlobalTheory.CoreHt
open GlobalTheory.ColumnNormCompare (numDatumOfParameters codeRec plRec)
attribute [local instance] GlobalTheory.Mem.Col2.starE


