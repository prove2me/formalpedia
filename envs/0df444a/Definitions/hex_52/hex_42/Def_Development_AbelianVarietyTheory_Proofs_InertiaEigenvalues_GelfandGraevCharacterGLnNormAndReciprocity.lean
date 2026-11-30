-- Prove2me | Definitions.hex_52.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GelfandGraevCharacterGLnNormAndReciprocity
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GelfandGraevCharacterGLnNormAndReciprocity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:48:59.001177+00:00
-- url     : https://prove2.me/theorems/5242dbfc-4112-5d21-9227-c15d6a09fd47
-- title:
--   Gelfand Graev Character GLn Norm And Reciprocity
-- statement:
--   Definitions and structural lemmas for Gelfand Graev Character GLn Norm And Reciprocity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GelfandGraevCharacterGLnNormAndReciprocity.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockDiagonalWithIdentityGLEqOneIff
import Definitions.hex_ef.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerDatumAndHalfLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
namespace GlobalTheory.GLq.GGNorm
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.GLq.GGNorm


