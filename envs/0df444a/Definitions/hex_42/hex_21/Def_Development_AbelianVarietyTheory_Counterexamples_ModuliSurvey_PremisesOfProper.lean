-- Prove2me | Definitions.hex_42.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
-- name    : Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_PremisesOfProper
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:22:47.357538+00:00
-- url     : https://prove2.me/theorems/422182a1-cfd2-5970-9861-4bf639c18fc8
-- title:
--   Premises Of Proper
-- statement:
--   Definitions and structural lemmas for Premises Of Proper, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/PremisesOfProper.lean

import Mathlib
import Definitions.hex_ab.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVStatement
import Definitions.hex_40.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapIdOfCommonGeneric
import Definitions.hex_01.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSabMapOfGroupIso
import Definitions.hex_08.hex_af.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvr
import Definitions.hex_5a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliFiniteSurjectiveOverGenericFamily
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
namespace GlobalTheory.ModelUniqueChecks
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end GlobalTheory.ModelUniqueChecks


