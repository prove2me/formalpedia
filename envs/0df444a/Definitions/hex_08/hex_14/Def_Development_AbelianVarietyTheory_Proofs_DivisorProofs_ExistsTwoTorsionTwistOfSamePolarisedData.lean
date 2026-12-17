-- Prove2me | Definitions.hex_08.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoTorsionTwistOfSamePolarisedData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwoTorsionTwistOfSamePolarisedData
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:58:24.287026+00:00
-- url     : https://prove2.me/theorems/0814b593-440f-54f0-afba-135c3a5573e5
-- title:
--   Exists Two Torsion Twist Of Same Polarised Data
-- statement:
--   Definitions and structural lemmas for Exists Two Torsion Twist Of Same Polarised Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTwoTorsionTwistOfSamePolarisedData.lean

import Mathlib
import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
import Definitions.hex_5b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoRefinementsSamePolarisedStatement
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslateOfMumfordBundleMatchStatement
import Definitions.hex_da.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrderTwoPointTorusExtensionTranslateStatement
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
namespace GlobalTheory.MumCmp
end GlobalTheory.MumCmp


