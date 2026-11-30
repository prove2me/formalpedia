-- Prove2me | Definitions.hex_28.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertiaStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertiaStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:11:53.176947+00:00
-- url     : https://prove2.me/theorems/280c39dd-b692-5098-a8af-a884936339e4
-- title:
--   Local Field Degree Eq Ramification Mul Inertia Statement
-- statement:
--   Definitions and structural lemmas for Local Field Degree Eq Ramification Mul Inertia Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalFieldDegreeEqRamificationMulInertiaStatement.lean

import Mathlib
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalFieldDegreeEqRamificationMulInertia
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise


