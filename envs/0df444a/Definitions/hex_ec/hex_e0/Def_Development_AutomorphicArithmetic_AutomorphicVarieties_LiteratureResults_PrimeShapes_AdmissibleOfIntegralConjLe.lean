-- Prove2me | Definitions.hex_ec.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_PrimeShapes_AdmissibleOfIntegralConjLe
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_PrimeShapes_AdmissibleOfIntegralConjLe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T09:41:12.074528+00:00
-- url     : https://prove2.me/theorems/ece07b27-b41a-56ab-ae3c-f47ee7955598
-- title:
--   Admissible Of Integral Conj Le
-- statement:
--   Definitions and structural lemmas for Admissible Of Integral Conj Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/PrimeShapes/AdmissibleOfIntegralConjLe.lean

import Definitions.hex_f4.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_TyDefs
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Lit.Ty
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Lit.Ty.IotaTransfer
variable {k k' G V V' W W' : Type} [Field k] [Field k'] [Group G]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k' V']
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k' W']
end UpperTheory.V.Lit.Ty.IotaTransfer


