-- Prove2me | Definitions.hex_94.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOrbitalIntegralStableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOrbitalIntegralStableStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:18:25.816153+00:00
-- url     : https://prove2.me/theorems/94f6b437-f4a2-5eda-8a20-15131a27de29
-- title:
--   Smooth Character Orbital Integral Stable Statement
-- statement:
--   Definitions and structural lemmas for Smooth Character Orbital Integral Stable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothCharacterOrbitalIntegralStableStatement.lean

import Mathlib
import Definitions.hex_42.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOrbitalIntegralStable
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


