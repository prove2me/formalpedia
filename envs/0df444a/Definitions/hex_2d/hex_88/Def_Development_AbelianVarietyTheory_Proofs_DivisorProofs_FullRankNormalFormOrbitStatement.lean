-- Prove2me | Definitions.hex_2d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbitStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T17:19:38.904334+00:00
-- url     : https://prove2.me/theorems/2d88e60c-1764-54a5-abe2-41423ce2ffff
-- title:
--   Full Rank Normal Form Orbit Statement
-- statement:
--   Definitions and structural lemmas for Full Rank Normal Form Orbit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankNormalFormOrbitStatement.lean

import Mathlib
import Definitions.hex_b0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbit
import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL


