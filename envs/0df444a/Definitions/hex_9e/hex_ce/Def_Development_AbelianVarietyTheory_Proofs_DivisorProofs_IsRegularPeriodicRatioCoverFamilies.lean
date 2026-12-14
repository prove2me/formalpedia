-- Prove2me | Definitions.hex_9e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularPeriodicRatioCoverFamilies
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularPeriodicRatioCoverFamilies
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T06:07:43.404914+00:00
-- url     : https://prove2.me/theorems/9eceba29-cb0d-5852-8736-7e522128198f
-- title:
--   Is Regular Periodic Ratio Cover Families
-- statement:
--   Definitions and structural lemmas for Is Regular Periodic Ratio Cover Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsRegularPeriodicRatioCoverFamilies.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfValEqZeroStatement
import Definitions.hex_38.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicHolomorphicSectionsRegularAbelianVarietyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechPer
end GlobalTheory.CechPer


