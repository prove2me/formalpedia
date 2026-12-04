-- Prove2me | Definitions.hex_bc.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SizeInequalitiesNoLevelPrimeColumnNormParameters
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SizeInequalitiesNoLevelPrimeColumnNormParameters
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:46:06.096502+00:00
-- url     : https://prove2.me/theorems/bc325034-9638-518b-a715-1021881184f4
-- title:
--   Size Inequalities No Level Prime Column Norm Parameters
-- statement:
--   Definitions and structural lemmas for Size Inequalities No Level Prime Column Norm Parameters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SizeInequalitiesNoLevelPrimeColumnNormParameters.lean

import Mathlib
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_36.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RecHeightSWith
import Definitions.hex_1b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLeLOfLeCond
import Definitions.hex_02.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockPartitionRowsNumericDatumMemIccStatement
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
namespace GlobalTheory.CoreHt.SizeRowsRec
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.ColumnNormCompare.SizeRows
end GlobalTheory.CoreHt.SizeRowsRec


