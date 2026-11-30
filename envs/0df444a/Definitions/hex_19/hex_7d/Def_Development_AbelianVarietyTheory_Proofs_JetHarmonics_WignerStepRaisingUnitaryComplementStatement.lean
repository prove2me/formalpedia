-- Prove2me | Definitions.hex_19.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerStepRaisingUnitaryComplementStatement
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerStepRaisingUnitaryComplementStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T14:06:05.51329+00:00
-- url     : https://prove2.me/theorems/197dbf60-3129-560b-8b60-adb65a3632a0
-- title:
--   Wigner Step Raising Unitary Complement Statement
-- statement:
--   Definitions and structural lemmas for Wigner Step Raising Unitary Complement Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/WignerStepRaisingUnitaryComplementStatement.lean

import Mathlib
import Definitions.hex_d7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WignerStepRaisingUnitaryComplement
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)


