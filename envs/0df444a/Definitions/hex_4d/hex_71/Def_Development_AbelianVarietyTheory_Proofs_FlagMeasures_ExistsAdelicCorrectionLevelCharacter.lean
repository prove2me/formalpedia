-- Prove2me | Definitions.hex_4d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicCorrectionLevelCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicCorrectionLevelCharacter
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T03:44:28.523084+00:00
-- url     : https://prove2.me/theorems/4d7173df-3379-5498-a2ed-bbe64b75eb29
-- title:
--   Exists Adelic Correction Level Character
-- statement:
--   Definitions and structural lemmas for Exists Adelic Correction Level Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAdelicCorrectionLevelCharacter.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportFrameAlongUnitaryAdelicStatement
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicFrameLevelConjFormLevelWithCharactersStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct


