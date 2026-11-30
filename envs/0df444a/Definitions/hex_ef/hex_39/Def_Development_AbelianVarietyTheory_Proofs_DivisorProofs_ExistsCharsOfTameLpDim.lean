-- Prove2me | Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharsOfTameLpDim
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharsOfTameLpDim
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T05:37:27.960709+00:00
-- url     : https://prove2.me/theorems/ef3921fc-d072-5efe-bd00-8a2136b0f990
-- title:
--   Exists Chars Of Tame Lp Dim
-- statement:
--   Definitions and structural lemmas for Exists Chars Of Tame Lp Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCharsOfTameLpDim.lean

import Mathlib
import Definitions.hex_11.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasExponentZeroIff_7c7b69a025385da3
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.TameInertiaChars
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
end GlobalTheory.TameInertiaChars
end


