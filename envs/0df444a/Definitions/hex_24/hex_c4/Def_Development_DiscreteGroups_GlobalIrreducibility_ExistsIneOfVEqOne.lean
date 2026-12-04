-- Prove2me | Definitions.hex_24.hex_c4.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsIneOfVEqOne
-- name    : Development_DiscreteGroups_GlobalIrreducibility_ExistsIneOfVEqOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:52:49.754944+00:00
-- url     : https://prove2.me/theorems/24c413b0-3ab8-5c57-ab06-cf2a712a34c0
-- title:
--   Exists Ine Of VEq One
-- statement:
--   Definitions and structural lemmas for Exists Ine Of VEq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsIneOfVEqOne.lean

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_71.hex_39.Def_GroundTheory_LocalFields_PrincipalUnitsModule
import Definitions.hex_39.hex_1d.Def_GroundTheory_LocalFields_PadicLogHom
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_9d.hex_15.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsOfMemKOne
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil ValuativeRel
namespace DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
section Art
variable {E' Ω : Type} [Field E'] [NumberField E'] [Field Ω] [Algebra E' Ω] [IsAlgClosure E' Ω]
  {A : ValuationSubring Ω} {w' : HeightOneSpectrum (𝓞 E')} {h' : IsPlaceOver A w'}
end Art
end DiscreteGroups.sglob.DzType


