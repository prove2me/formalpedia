-- Prove2me | Definitions.hex_7a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrime
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:41:01.167831+00:00
-- url     : https://prove2.me/theorems/7a84c29a-f399-515f-af67-6205c12d649f
-- title:
--   Standard Additive Character Local Ne One Split Prime
-- statement:
--   Definitions and structural lemmas for Standard Additive Character Local Ne One Split Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/StandardAdditiveCharacterLocalNeOneSplitPrime.lean

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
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
namespace GlobalTheory.St.G.PsiLoc
section Ad
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Ad
end GlobalTheory.St.G.PsiLoc
end


