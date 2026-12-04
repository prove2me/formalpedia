-- Prove2me | Definitions.hex_8b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SharpUnitAtBadPrimesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SharpUnitAtBadPrimesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:30:51.209555+00:00
-- url     : https://prove2.me/theorems/8b2e4edb-cdfc-5092-9155-58c2490d8fc2
-- title:
--   Sharp Unit At Bad Primes Statement
-- statement:
--   Definitions and structural lemmas for Sharp Unit At Bad Primes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SharpUnitAtBadPrimesStatement.lean

import Mathlib
import Definitions.hex_d2.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SharpUnitAtBadPrimes
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ColHeightSharpWith
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms GlobalTheory.CoreHt GlobalTheory.Core.Ht2
open scoped ComplexOrder


