-- Prove2me | Definitions.hex_f8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIdeleModuleExistsRatStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIdeleModuleExistsRatStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:51:38.357605+00:00
-- url     : https://prove2.me/theorems/f88a8b21-5fbe-58ca-8937-4d39906c807b
-- title:
--   Finite Idele Module Exists Rat Statement
-- statement:
--   Definitions and structural lemmas for Finite Idele Module Exists Rat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteIdeleModuleExistsRatStatement.lean

import Mathlib
import Definitions.hex_a6.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteIdeleModuleExistsRat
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


