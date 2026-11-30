-- Prove2me | Definitions.hex_4c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfIsotropicBlocks
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfIsotropicBlocks
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:21:53.135142+00:00
-- url     : https://prove2.me/theorems/4cb8b515-bc87-5efa-8113-0c071bd9f5df
-- title:
--   Exists Orthonormal Frame Of Isotropic Blocks
-- statement:
--   Definitions and structural lemmas for Exists Orthonormal Frame Of Isotropic Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalFrameOfIsotropicBlocks.lean

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_36.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermitianSqrtInSignedUnitaryGroupStatement
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ Jm_mul_self Jm_conjTranspose)
noncomputable section
namespace GlobalTheory.FrameCompletion
end GlobalTheory.FrameCompletion


