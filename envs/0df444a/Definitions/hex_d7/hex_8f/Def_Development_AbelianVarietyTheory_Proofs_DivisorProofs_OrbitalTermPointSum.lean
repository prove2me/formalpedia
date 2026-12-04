-- Prove2me | Definitions.hex_d7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalTermPointSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalTermPointSum
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:28:33.805574+00:00
-- url     : https://prove2.me/theorems/d78f7495-bb6e-5551-8aae-04791ce11145
-- title:
--   Orbital Term Point Sum
-- statement:
--   Definitions and structural lemmas for Orbital Term Point Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalTermPointSum.lean

import Mathlib
import Definitions.hex_c2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnihilatorOfAnnihilatorLe
import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical


