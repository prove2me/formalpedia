-- Prove2me | Definitions.hex_f8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T16:24:07.703712+00:00
-- url     : https://prove2.me/theorems/f8150866-9780-5439-9419-6f3af58df022
-- title:
--   Hodge Into De Rham Injective
-- statement:
--   Definitions and structural lemmas for Hodge Into De Rham Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeIntoDeRhamInjective.lean

import Mathlib
import Definitions.hex_24.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeIntoDeRhamInjectiveImports
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_eb.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasicoherentHomFromAffineStatement
import Definitions.hex_f5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeAffineBaseChangeStatement
import Definitions.hex_8b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeSubbundleCorrespondentExistsStatement
import Definitions.hex_11.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceUniqueRightStatement
import Definitions.hex_22.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceUniqueLeftStatement
import Definitions.hex_f5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceSurjectiveStatement
import Definitions.hex_ae.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemePullbackFstCommStatement
import Definitions.hex_ff.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeCorrespondenceLinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  GlobalTheory.DeRham GlobalTheory.DeRhamSheaf GlobalTheory.LieVB
namespace GlobalTheory.HodgeSub
open GlobalTheory.Published
end GlobalTheory.HodgeSub


