-- Prove2me | Definitions.hex_f3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicFrameLevelConjFormLevelWithCharacters
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicFrameLevelConjFormLevelWithCharacters
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:51:24.931174+00:00
-- url     : https://prove2.me/theorems/f3b67b37-4a23-5982-a5ee-ad7c3175bdaa
-- title:
--   Adelic Frame Level Conj Form Level With Characters
-- statement:
--   Definitions and structural lemmas for Adelic Frame Level Conj Form Level With Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicFrameLevelConjFormLevelWithCharacters.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryOfFiniteSupportStatement
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlaceStatement
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualLatticeLocalCharacterizationStatement
import Definitions.hex_48.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialOnDualQuotientIffMemLocalUnitaryStatement
import Definitions.hex_88.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlaceStatement
import Definitions.hex_46.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocallySelfDualOfHermitianLatticeOfLevelStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalLevelCharacterMatchAtTypePrimeStatement
import Definitions.hex_a4.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocalStatement
import Definitions.hex_f3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StepLevelTLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
namespace GlobalTheory.St.G.LvlZero
section SlopeTestRemainingChoices
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end SlopeTestRemainingChoices
end GlobalTheory.St.G.LvlZero


