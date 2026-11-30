-- Prove2me | Definitions.hex_00.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolumeOfBallBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolumeOfBallBoundStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T15:12:53.823263+00:00
-- url     : https://prove2.me/theorems/00c7ed9e-4934-5cf4-87e5-83180db752b0
-- title:
--   Volume Of Ball Bound Statement
-- statement:
--   Definitions and structural lemmas for Volume Of Ball Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VolumeOfBallBoundStatement.lean

import Mathlib
import Definitions.hex_d1.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VolumeOfBallBound
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal


