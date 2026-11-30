-- Prove2me | Definitions.hex_fc.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjToricPeriodCoordinateSumOverClassesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjToricPeriodCoordinateSumOverClassesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T16:51:20.882059+00:00
-- url     : https://prove2.me/theorems/fc82205e-e58d-5b4a-bc17-df688a775a08
-- title:
--   Conj Toric Period Coordinate Sum Over Classes Statement
-- statement:
--   Definitions and structural lemmas for Conj Toric Period Coordinate Sum Over Classes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjToricPeriodCoordinateSumOverClassesStatement.lean

import Mathlib
import Definitions.hex_8f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjToricPeriodCoordinateSumOverClasses
import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport
open GlobalTheory.ToricTransport (coordIn)
open scoped nonZeroDivisors


