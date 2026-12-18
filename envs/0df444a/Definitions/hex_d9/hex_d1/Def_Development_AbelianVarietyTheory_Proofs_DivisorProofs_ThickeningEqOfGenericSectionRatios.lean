-- Prove2me | Definitions.hex_d9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningEqOfGenericSectionRatios
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningEqOfGenericSectionRatios
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:08:32.737701+00:00
-- url     : https://prove2.me/theorems/d9d19992-a5dc-5e54-8ec3-20199fdfabea
-- title:
--   Thickening Eq Of Generic Section Ratios
-- statement:
--   Definitions and structural lemmas for Thickening Eq Of Generic Section Ratios, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThickeningEqOfGenericSectionRatios.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_de.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioEqRefl
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_69.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FstGenericAppInjective
import Definitions.hex_39.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecRatioAppRestrict
import Definitions.hex_22.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalEndSecCoNonzeroLift
import Definitions.hex_1c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemBasicOpenOfSectionRatioEqBasePointStatement
import Definitions.hex_66.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupMorphismsAgreeOfSectionRatiosStatement
import Definitions.hex_6a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianThickeningHomEqOfEqOnOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum
end GlobalTheory.Mum


