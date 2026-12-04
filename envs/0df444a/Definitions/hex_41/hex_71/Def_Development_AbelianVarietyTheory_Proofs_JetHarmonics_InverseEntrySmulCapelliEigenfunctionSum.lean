-- Prove2me | Definitions.hex_41.hex_71.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InverseEntrySmulCapelliEigenfunctionSum
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_InverseEntrySmulCapelliEigenfunctionSum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:55.060146+00:00
-- url     : https://prove2.me/theorems/4171d41a-42c6-59a9-a15b-0330203d7d79
-- title:
--   Inverse Entry Smul Capelli Eigenfunction Sum
-- statement:
--   Definitions and structural lemmas for Inverse Entry Smul Capelli Eigenfunction Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/InverseEntrySmulCapelliEigenfunctionSum.lean

import Mathlib
import Definitions.hex_54.hex_af.Def_Formalism_HermitianCurvature_StatementU
import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_66.hex_cd.Def_Formalism_HermitianCurvature_LetterProductDoubleDegreeCount
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CovectorMultiplierShift
import Definitions.hex_03.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EhInvEntry
import Definitions.hex_0a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliModuleModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Finset
namespace GlobalTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end GlobalTheory


