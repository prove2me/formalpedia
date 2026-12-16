-- Prove2me | Definitions.hex_30.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfPeriodicRegularDifferencesRatioCover
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularOfPeriodicRegularDifferencesRatioCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:27:37.869934+00:00
-- url     : https://prove2.me/theorems/30adcf6f-79a4-57a8-b27a-b8509a488e2e
-- title:
--   Regular Of Periodic Regular Differences Ratio Cover
-- statement:
--   Definitions and structural lemmas for Regular Of Periodic Regular Differences Ratio Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RegularOfPeriodicRegularDifferencesRatioCover.lean

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_4e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulEqRegularValueBasicOpenStatement
import Definitions.hex_35.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularPeriodicRatioCoverFamiliesStatement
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


