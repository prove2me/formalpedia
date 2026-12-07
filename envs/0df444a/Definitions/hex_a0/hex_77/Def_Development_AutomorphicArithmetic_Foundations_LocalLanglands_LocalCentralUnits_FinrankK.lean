-- Prove2me | Definitions.hex_a0.hex_77.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_FinrankK
-- name    : Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_FinrankK
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:24:32.981268+00:00
-- url     : https://prove2.me/theorems/a077fa4d-ac89-5b05-8f89-7fe894848bdc
-- title:
--   Finrank K
-- statement:
--   Definitions and structural lemmas for Finrank K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/FinrankK.lean

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_fb.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGalRes
import Definitions.hex_28.hex_31.Def_Development_DiscreteGroups_GlobalIrreducibility_DzIneEq
import Definitions.hex_24.hex_c4.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsIneOfVEqOne
import Definitions.hex_13.hex_1b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzNormV
import Definitions.hex_30.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzTameRec
import Definitions.hex_61.hex_4d.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_ArtEx
import Definitions.hex_aa.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TameArt
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RestrictsExists
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Zero.LLC
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w} {g n : ℕ} [Fact g.Prime]
end UpperTheory.Zero.LLC
end


