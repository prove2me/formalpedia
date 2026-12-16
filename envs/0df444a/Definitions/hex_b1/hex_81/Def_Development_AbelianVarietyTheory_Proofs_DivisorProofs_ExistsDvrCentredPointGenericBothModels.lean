-- Prove2me | Definitions.hex_b1.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrCentredPointGenericBothModels
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrCentredPointGenericBothModels
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:38:00.062482+00:00
-- url     : https://prove2.me/theorems/b1819394-6abe-5408-9707-e1dd1bf00a0f
-- title:
--   Exists Dvr Centred Point Generic Both Models
-- statement:
--   Definitions and structural lemmas for Exists Dvr Centred Point Generic Both Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrCentredPointGenericBothModels.lean

import Mathlib
import Definitions.hex_f7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrCentre
import Definitions.hex_9d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFunctionFieldOfIsDominant
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DvrTrait
open GlobalTheory.Points
end GlobalTheory.DvrTrait


