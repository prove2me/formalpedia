-- Prove2me | Definitions.hex_22.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrimeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrimeStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:22:40.245141+00:00
-- url     : https://prove2.me/theorems/22061fa2-8e08-542a-afbf-7a203850dbc7
-- title:
--   Card Lattice Quot Prime Statement
-- statement:
--   Definitions and structural lemmas for Card Lattice Quot Prime Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrimeStatement.lean

import Mathlib
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical


